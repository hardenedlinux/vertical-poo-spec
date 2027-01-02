/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Dafny Hard-Cases Production Suite #4 (Financial Services):
  Order-Book / Auction Push-vs-Pull Griefing DoS & Unbounded Escrow Conservation
  (reproducing empirical Dafny issues `#4162` / `#3309`).

  - Buggy push-refund auction: a malicious highest bidder (`griefBid`) causes
    synchronous push-refund to revert, permanently locking subsequent bids and
    finalization (`griefBlocked := true`).
  - Hardened pull-withdrawal auction: outbid funds accumulate in `pendingRefunds`
    so honest bidders can ALWAYS outbid, withdraw, and finalize; proves exact
    unbounded escrow conservation (`escrowBalance = highestBid + pendingRefunds`)
    strictly inside Lean 4's kernel (`0 sorryAx`, `0 native_decide`, `0 SMT`).
-/

import LeanPoo

namespace VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture

open Lean (Json)
open LeanPoo.Business
open LeanPoo.Business.Syntax
open LeanPoo.Verification
open LeanPoo.Challenge

/-! ## 1. State Machine: Buggy Push-Refund vs. Hardened Pull-Withdrawal Auction -/

structure AuctionState where
  highestBid : Nat
  pendingRefunds : Nat
  escrowBalance : Nat
  maliciousLeader : Bool
  griefBlocked : Bool
  finalized : Bool
  deriving DecidableEq, Repr

inductive AuctionAction where
  | bid (amount : Nat)
  | griefBid (amount : Nat)
  | withdrawRefund
  | finalize
  deriving DecidableEq, Repr

def auctionInitState : AuctionState :=
  { highestBid := 0, pendingRefunds := 0, escrowBalance := 0,
    maliciousLeader := false, griefBlocked := false, finalized := false }

def auctionIsInit (s : AuctionState) : Bool :=
  s == auctionInitState

def auctionConservationInv (s : AuctionState) : Bool :=
  s.escrowBalance == s.highestBid + s.pendingRefunds && !s.griefBlocked

/-- Buggy push-refund auction: attempting to outbid a `maliciousLeader` fails
synchronous push-refund and wedges the auction (`griefBlocked := true`). -/
def buggyAuctionStep (s : AuctionState) : List (AuctionAction × AuctionState) :=
  if s.finalized then []
  else
    let bids := [10, 20].filterMap fun amt =>
      if amt > s.highestBid then
        if s.maliciousLeader then
          some (.bid amt, { s with griefBlocked := true })
        else
          some (.bid amt,
            { s with
              highestBid := amt
              escrowBalance := s.escrowBalance + amt - s.highestBid
              maliciousLeader := false })
      else none
    let grief :=
      if 10 > s.highestBid then
        [(.griefBid 10,
          { s with
            highestBid := 10
            escrowBalance := s.escrowBalance + 10 - s.highestBid
            maliciousLeader := true })]
      else []
    let fin :=
      if s.highestBid > 0 && !s.griefBlocked then
        [(.finalize, { s with finalized := true })]
      else []
    bids ++ grief ++ fin

/-- Hardened pull-withdrawal auction: outbid funds credit `pendingRefunds`
without external push calls, eliminating griefing locks while preserving exact
escrow conservation (`escrowBalance = highestBid + pendingRefunds`). -/
def hardenedAuctionStep (s : AuctionState) : List (AuctionAction × AuctionState) :=
  if s.finalized then []
  else
    let bids := [10, 20].filterMap fun amt =>
      if amt > s.highestBid then
        some (.bid amt,
          { s with
            highestBid := amt
            pendingRefunds := s.pendingRefunds + s.highestBid
            escrowBalance := s.escrowBalance + amt
            maliciousLeader := false })
      else none
    let grief :=
      if 10 > s.highestBid then
        [(.griefBid 10,
          { s with
            highestBid := 10
            pendingRefunds := s.pendingRefunds + s.highestBid
            escrowBalance := s.escrowBalance + 10
            maliciousLeader := true })]
      else []
    let wd :=
      if s.pendingRefunds > 0 && s.escrowBalance ≥ s.pendingRefunds then
        [(.withdrawRefund,
          { s with
            pendingRefunds := 0
            escrowBalance := s.escrowBalance - s.pendingRefunds })]
      else []
    let fin :=
      if s.highestBid > 0 then
        [(.finalize, { s with finalized := true })]
      else []
    bids ++ grief ++ wd ++ fin

/-! ## 2. Unbounded Zero-SMT Escrow Conservation Proof (`0 sorryAx`) -/

theorem hardenedAuction_step_preserves_conservation
    (s : AuctionState) (a : AuctionAction) (s' : AuctionState)
    (hInv : auctionConservationInv s = true)
    (hStep : (a, s') ∈ hardenedAuctionStep s) :
    auctionConservationInv s' = true := by
  unfold auctionConservationInv at hInv ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hInv ⊢
  unfold hardenedAuctionStep at hStep
  split at hStep
  · cases hStep
  · simp only [List.mem_append] at hStep
    rcases hStep with ((hBid | hGrief) | hWd) | hFin
    · simp only [List.mem_filterMap] at hBid
      rcases hBid with ⟨amt, _, hSome⟩
      split at hSome
      · injection hSome with hEq
        cases hEq
        dsimp only
        exact ⟨by omega, hInv.2⟩
      · cases hSome
    · split at hGrief
      · simp only [List.mem_singleton] at hGrief
        cases hGrief
        dsimp only
        exact ⟨by omega, hInv.2⟩
      · cases hGrief
    · split at hWd
      · simp only [List.mem_singleton] at hWd
        cases hWd
        dsimp only
        exact ⟨by omega, hInv.2⟩
      · cases hWd
    · split at hFin
      · simp only [List.mem_singleton] at hFin
        cases hFin
        dsimp only
        exact ⟨by omega, hInv.2⟩
      · cases hFin

theorem hardenedAuction_reachable_preserves_conservation
    (s : AuctionState)
    (hReach : Reachable auctionIsInit (fun st a st' => (a, st') ∈ hardenedAuctionStep st) s) :
    auctionConservationInv s = true := by
  induction hReach with
  | init hInit =>
      simp only [auctionIsInit, beq_iff_eq] at hInit
      rw [hInit]; decide
  | step _ hStep ih =>
      exact hardenedAuction_step_preserves_conservation _ _ _ ih hStep

/-! ## 3. Declarative `BusinessSpec` & `$appendOnly` Griefing Threat Catalog -/

def auctionBusinessSpec : BusinessSpec AuctionState AuctionAction where
  name := "financial-auction-pull-settlement"
  protocol :=
    { inv := fun s => auctionConservationInv s = true
      authorized := fun _ _ => True
      transition := fun s a s' => (a, s') ∈ hardenedAuctionStep s
      step_sound := fun s a s' hInv _ hStep =>
        hardenedAuction_step_preserves_conservation s a s' hInv hStep }
  threats :=
    [ { name := "escrow-conservation-breach"
        isAttack := fun s => s.escrowBalance != s.highestBid + s.pendingRefunds } ]

def auctionThreatCatalog : List (ThreatGoal AuctionState) :=
  [ { name := "push-refund-grief-lock"
      isAttack := fun s => s.griefBlocked } ]

def auctionFinalizedGoal : WorkflowGoal AuctionState :=
  { name := "auction-clean-finalized"
    isReached := fun s => s.finalized && !s.griefBlocked && s.highestBid == 20 && s.pendingRefunds == 0
    description := "Honest bidder outbids malicious leader, refund is pulled, and auction finalizes cleanly" }

end VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture
