import Examples.Enterprise.AWS.FinancialServices.ClaimSettlement
import LeanPoo.Proof.Reuse

/-! The transaction-owner overlay changes the banking decision. The
insurance Gateway decision depends on a different key, so its certificate
can be transported by LeanPOO's public reuse theorem. -/

namespace VerticalPooSpec.AWS.ClaimSettlementRevision

open LeanPoo.Proof

inductive Owner where
  | claims
  | bank
  deriving DecidableEq, BEq, Repr

def Value (_ : Owner) : Type := Bool

def obligation (owner : Owner) : Obligation Owner Value where
  dependencies := [owner]
  holds := fun state => state owner = true
  stable := by
    intro before after agreement result
    exact (agreement owner (by simp)).symm.trans result

def claimsObligation : Obligation Owner Value := obligation .claims
def bankObligation : Obligation Owner Value := obligation .bank

def baseline
    (programContext : VerticalPooSpec.Functional.Program VerticalPooSpec.LakehouseGatewayExample.model VerticalPooSpec.LakehouseGatewayExample.schema × VerticalPooSpec.Functional.Program VerticalPooSpec.MultiAccountBankingExample.model VerticalPooSpec.MultiAccountBankingExample.schema :=
      (VerticalPooSpec.LakehouseGatewayExample.program, VerticalPooSpec.MultiAccountBankingExample.program)) : ProofObject Owner Value where
  state := fun
    | .claims =>
        (VerticalPooSpec.LakehouseGatewayExample.decideAt (programContext := programContext.1)) "FailClosed"
          (VerticalPooSpec.LakehouseGatewayExample.request
            VerticalPooSpec.LakehouseGatewayExample.adjusterUS
            VerticalPooSpec.LakehouseGatewayExample.queryClaims (some "US")) ==
          some .allow &&
        (VerticalPooSpec.LakehouseGatewayExample.decideAt (programContext := programContext.1)) "FailClosed"
          (VerticalPooSpec.LakehouseGatewayExample.request
            VerticalPooSpec.LakehouseGatewayExample.adjusterUS
            VerticalPooSpec.LakehouseGatewayExample.claimDetails (some "US")) ==
          some .allow
    | .bank =>
        (VerticalPooSpec.MultiAccountBankingLineage.plannedRouteAllowed (programContext := programContext.2))
          "SourceM2M" "OwnerCombined"
  obligations := [claimsObligation, bankObligation]

theorem baselineCertificate : Certificate baseline := by
  intro candidate membership
  simp only [baseline, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with same | same
  · subst candidate
    change (VerticalPooSpec.LakehouseGatewayExample.decideAt "FailClosed"
      (VerticalPooSpec.LakehouseGatewayExample.request
        VerticalPooSpec.LakehouseGatewayExample.adjusterUS
        VerticalPooSpec.LakehouseGatewayExample.queryClaims (some "US")) ==
      some .allow &&
      VerticalPooSpec.LakehouseGatewayExample.decideAt "FailClosed"
        (VerticalPooSpec.LakehouseGatewayExample.request
          VerticalPooSpec.LakehouseGatewayExample.adjusterUS
          VerticalPooSpec.LakehouseGatewayExample.claimDetails (some "US")) ==
        some .allow) = true
    native_decide
  · subst candidate
    change VerticalPooSpec.MultiAccountBankingLineage.plannedRouteAllowed
      "SourceM2M" "OwnerCombined" = true
    native_decide

/-- The patch value comes from the actual banking route under its incident
    overlay, rather than an invented Boolean flag. -/
def bankPause
    (programContext : VerticalPooSpec.Functional.Program VerticalPooSpec.MultiAccountBankingExample.model VerticalPooSpec.MultiAccountBankingExample.schema :=
      VerticalPooSpec.MultiAccountBankingExample.program) : Patch Owner Value :=
  Patch.set .bank
    ((VerticalPooSpec.MultiAccountBankingLineage.plannedRouteAllowed (programContext := programContext))
      "SourceM2M" "TransferPaused")

theorem claimsUnaffected : unaffected claimsObligation bankPause := by
  intro key membership
  simp [claimsObligation, obligation] at membership
  subst key
  simp [bankPause, Patch.set]

theorem claimsCertificateReused :
    claimsObligation.holds (append baseline bankPause).state :=
  reuse baseline bankPause baselineCertificate claimsObligation
    (by simp [baseline]) claimsUnaffected

theorem bankCertificateInvalidated :
    ¬ bankObligation.holds (append baseline bankPause).state := by
  change VerticalPooSpec.MultiAccountBankingLineage.plannedRouteAllowed
    "SourceM2M" "TransferPaused" ≠ true
  native_decide

end VerticalPooSpec.AWS.ClaimSettlementRevision
