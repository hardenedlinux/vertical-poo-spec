/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Verification & Axiom Hygiene Audit for Dafny Hard-Cases Suite #4
  (Auction Push-vs-Pull Griefing DoS & Unbounded Escrow Conservation).
-/

import Productions.FinancialServices.AuctionGriefingFixture

namespace VerticalPooSpec.Tests.FinancialServices.AuctionGriefingAudit

open VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture
open LeanPoo.Challenge

#guard !buggyAuctionFiniteStates.isEmpty
#guard !hardenedAuctionFiniteStates.isEmpty
#guard match buggyAuctionLadderOutcome with
  | .refuted round pol tr rep =>
      round == 1 &&
      pol.extraThreats == ["push-refund-grief-lock"] &&
      tr.steps.length == 2 &&
      ((rep.getObjVal? "reproducer").toOption.bind
        (fun j => (j.getObjValAs? String "schema").toOption)) == some "leanpoo.reproducer.v1"
  | .exhaustedFrontier _ _ _ _ => false
#guard match hardenedAuctionLadderOutcome with
  | .exhaustedFrontier rounds _ _ frontier =>
      rounds == 2 &&
      (frontier.getObjValAs? String "schema").toOption == some "leanpoo.overlay-ladder-frontier.v1"
  | .refuted _ _ _ _ => false
#guard auctionPipelineAuditOk == true

/-! ## Live C4 Overlay-Bridge & Open JSON Hydration Guards -/

private def auctionC4BaseCfg : Lean.Json :=
  Lean.Json.mkObj
    [ ("$sealed", .arr #[.str "refundPattern"]),
      ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Lean.Json.mkObj [("maxDepth", .num 12), ("maxExpanded", .num 512)]),
      ("refundPattern", .str "pull-over-push"),
      ("maxDepth", .num 12),
      ("maxExpanded", .num 512),
      ("minHeldOut", .num 2),
      ("prototypes", .arr #[.str "witness-replay"]) ]

#guard (LeanPoo.Evolution.evaluateOverlayTransition auctionC4BaseCfg
  (Lean.Json.mkObj [("maxDepth", .num 20), ("maxExpanded", .num 2048),
    ("minHeldOut", .num 3), ("prototypes+", .arr #[.str "monotonic-evolution"])])
  "sha256:vps-auction-kernel-v1" 1 []).verdict == .improved

private def auctionC4Graph : LeanPoo.Evolution.EvolutionGraph :=
  { rootId := "gen-0"
    nodes :=
      [ { nodeId := "gen-0"
          kernelDigest := "sha256:vps-auction-kernel-v1"
          floor := { minDepth := 12, minExpanded := 512, minHeldOut := 2, requiredPrototypes := ["witness-replay"] } } ]
    edges := [] }

#guard match auctionC4Graph.admitOverlayEdge
    "gen-0" "gen-1" "auction-trace" "append-only-wipe" auctionC4BaseCfg
    (Lean.Json.mkObj [("prototypes", .arr #[])]) with
  | .rejected .kernelTampered _ => true
  | _ => false

#guard match LeanPoo.Evolution.decodeEvolutionProbesFieldE
    (.arr #[Lean.Json.mkObj
      [ ("label", .str "auction-c4-hydrated"), ("kernelDigest", .str "sha256:vps-auction-kernel-v1"),
        ("baseConfig", auctionC4BaseCfg),
        ("overlayPatch", Lean.Json.mkObj [("prototypes", .arr #[])]) ]]) with
  | .ok [p] => p.verdict == .kernelTampered
  | _ => false

#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.hardenedAuction_step_preserves_conservation
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.hardenedAuction_reachable_preserves_conservation
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_ladder_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.hardened_auction_liveness_certified
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.weak_auction_inv_cti_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_griefing_trap_certified
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_assumption_collapse_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_interleaving_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_migration_breakage_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_isomorphic_bid_scale_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_sealed_bid_nonInterference_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_host_replay_disproved
#print axioms VerticalPooSpec.Production.FinancialServices.AuctionGriefingFixture.buggy_auction_evolution_regression_disproved

end VerticalPooSpec.Tests.FinancialServices.AuctionGriefingAudit
