/-
  SPDX-FileCopyrightText: 2026 hardenedlinux Linux Team and Contributors
  SPDX-License-Identifier: LGPL-2.1-or-later

  Atomic Cross-Generation Transition Closure Audit Helper for Financial Services
  (`Tests.FinancialServices.EvolutionClosureAudit`).

  Exercises `LeanPoo.Evolution.CrossGenerationClosure` and the 34th C11/Bun FFI
  (`exportEvolutionCertifyGenerationTransition`) end-to-end so the kernel
  atomically verifies built-in slot anti-override, adaptive scope completeness,
  kernel-computed `diffMixinObligations`, and selective `CertificateTransfer`
  without trusting any caller-supplied diff.
-/

import LeanPoo.Evolution.CrossGenerationClosure
import LeanPoo.FFI.CrossGenerationClosureExports

namespace VerticalPooSpec.Tests.FinancialServices.EvolutionClosureAudit

open Lean (Json)
open LeanPoo.Evolution
open LeanPoo.FFI

/-- Execute atomic Gen 1 -> Gen 2 cross-generation transition closure checks
via `exportEvolutionCertifyGenerationTransition` for one Financial Services
production audit suite. -/
def verifyFinancialCrossGenClosure (tag : String) : Bool :=
  let builtInCapExt := Json.mkObj
    [ ("requiredSlots+", .arr #[.str "fin-reasoner"]),
      ("slotSpecs", Json.mkObj
        [ ("fin-reasoner", Json.mkObj
            [ ("whenToUse", .str "Enable financial reasoning engine on multi-step ledger transitions."),
              ("mandatoryTriggers", .arr #[.str "ledger-transition"]),
              ("requiredObligations", .arr #[.str "record-lineage"]),
              ("entrypoints", .arr #[.str "VerticalPooSpec.Tests.FinancialServices"]),
              ("minimalTemplate", Json.mkObj
                [ ("mode", .str "enabled"),
                  ("rationale", .str "<why>"),
                  ("targetHazards", .arr #[.str "<hazard>"]),
                  ("providedObligations", .arr #[.str "record-lineage"]) ]),
              ("hardChecksEnforced", .arr #[.str "no-omitted-slot", .str "no-bare-boolean-escape"]) ]) ]) ]
  let baseCons := Json.mkObj
    [ ("baseId", .str "base-financial-conservation"),
      ("description", .str "Financial double-entry conservation base"),
      ("whenApplicable", .str "All multi-leg ledger and treasury movements"),
      ("prototype", Json.mkObj [("activeInvariants", .arr #[.str "conservation-zero-sum"])]) ]
  let mixinCut := Json.mkObj
    [ ("mixinId", .str "mixin-fx-cut"),
      ("description", .str "Cross-currency FX rounding and cutoff invariant"),
      ("whenToAdopt", .str "Adopt when cross-currency settlement triggers fire"),
      ("reasoningPrompts", .arr #[.str "Bound rounding remainder across legs"]),
      ("mandatoryTriggers", .arr #[.str "fx-settlement"]),
      ("requiredSlots", .arr #[.str "roundingBound"]),
      ("guideTemplate", Json.mkObj
        [ ("mode", .str "adopted"),
          ("reasoning", .str "<why>"),
          ("boundSlots", Json.mkObj [("roundingBound", .str "<bound>")]) ]),
      ("prototype", Json.mkObj [("activeInvariants+", .arr #[.str "fx-rounding-bounded"])]) ]
  let mixinConsV1 := Json.mkObj
    [ ("mode", .str "adopted"),
      ("reasoning", .str "FX cutoff bound enforced for Gen 2 multi-currency clearing."),
      ("boundSlots", Json.mkObj [("roundingBound", .str "1bp-ceil")]) ]
  let mkProposal (capExts : List Json) : Json :=
    Json.mkObj
      [ ("projectId", .str s!"{tag}-fin-closure"),
        ("capabilityExtensions", .arr capExts.toArray),
        ("capabilityDecisions", Json.mkObj
          [ ("fin-reasoner", Json.mkObj
              [ ("mode", .str "enabled"),
                ("rationale", .str "Multi-generation financial transition audited with full lineage."),
                ("targetHazards", .arr #[.str "conservation-drift"]),
                ("providedObligations", .arr #[.str "record-lineage"]) ]) ]),
        ("selectedBases", .arr #[.str "base-financial-conservation"]),
        ("observedTriggers", .arr #[.str "ledger-transition", .str "fx-settlement"]),
        ("verifiedTheorems", .arr #[]),
        ("mixinDecisions", Json.mkObj [("mixin-fx-cut", mixinConsV1)]),
        ("specialization", Json.mkObj [("activeInvariants+", .arr #[.str s!"{tag}-spec-v2"])]),
        ("soundnessExtensions", .arr #[]),
        ("soundnessClaim", Json.mkObj
          [ ("targetId", .str s!"{tag}-fin-closure"),
            ("premiseWitnessCount", .num 2),
            ("uninhabitedPremises", .arr #[]),
            ("mutantRefutationCount", .num 2),
            ("hostDifferentialMismatches", .num 0),
            ("providedWitnessClasses", .arr #[]) ]),
        ("baseTriggerCoverage", .arr #[Json.mkObj
          [ ("baseId", .str "base-financial-conservation"),
            ("coveredTriggers", .arr #[.str "ledger-transition"]) ]]),
        ("specializedCoverages", .arr #[]) ]
  let mkReq (capExts : List Json) (baseDigest : String) (reproofs : List Json) : String :=
    (Json.mkObj
      [ ("builtInCapabilitySlots", .arr #[.str "fin-reasoner"]),
        ("builtInCapabilityExtensions", .arr #[builtInCapExt]),
        ("builtInSoundnessExtensions", .arr #[]),
        ("baseCatalog", .arr #[baseCons]),
        ("mixinCatalog", .arr #[mixinCut]),
        ("prior", Json.mkObj
          [ ("generation", .num 1),
            ("inheritedBases", .arr #[.str "base-financial-conservation"]),
            ("adoptedMixins", .arr #[]),
            ("mergedPrototype", Json.mkObj [("activeInvariants", .arr #[.str "conservation-zero-sum"])]) ]),
        ("priorBindings", Json.mkObj []),
        ("priorLedger", .arr #[Json.mkObj
          [ ("obligationId", .str "base-financial-conservation"),
            ("kind", .str "base"),
            ("bindingDigest", .str s!"sha256:{tag}-cons-v1"),
            ("theoremRef", .str s!"VerticalPooSpec.{tag}.cons_v1"),
            ("kernelHash", .str "lean4:f7b51cb") ]]),
        ("proposal", mkProposal capExts),
        ("bindingDigests", Json.mkObj
          [ ("base-financial-conservation", .str baseDigest),
            ("mixin-fx-cut", .str s!"sha256:{tag}-fx-v2") ]),
        ("specializedExpected", .arr #[]),
        ("reproofReceipts", .arr reproofs.toArray) ]).compress
  let validReproof := Json.mkObj
    [ ("obligationId", .str "mixin-fx-cut"),
      ("kind", .str "mixin"),
      ("bindingDigest", .str s!"sha256:{tag}-fx-v2"),
      ("theoremRef", .str s!"VerticalPooSpec.{tag}.fx_v2"),
      ("kernelHash", .str "lean4:f7b51cb"),
      ("soundnessAdmitted", .bool true) ]
  let overrideResp := exportEvolutionCertifyGenerationTransition
    (mkReq [Json.mkObj [("slotSpecs", Json.mkObj [("fin-reasoner", Json.mkObj [])])]]
           s!"sha256:{tag}-cons-v1" [validReproof])
  let missingReproofResp := exportEvolutionCertifyGenerationTransition
    (mkReq [] s!"sha256:{tag}-cons-v1" [])
  let staleDigestResp := exportEvolutionCertifyGenerationTransition
    (mkReq [] s!"sha256:{tag}-forged-cons" [validReproof])
  let certifiedResp := exportEvolutionCertifyGenerationTransition
    (mkReq [] s!"sha256:{tag}-cons-v1" [validReproof])
  (overrideResp.splitOn "\"rejected-builtin-slot-override\"").length > 1 &&
  (overrideResp.splitOn "\"certified\":false").length > 1 &&
  (missingReproofResp.splitOn "\"rejected-certificate-transfer\"").length > 1 &&
  (staleDigestResp.splitOn "\"rejected-certificate-transfer\"").length > 1 &&
  (certifiedResp.splitOn "\"certified\":true").length > 1 &&
  (certifiedResp.splitOn "\"status\":\"certified\"").length > 1 &&
  (certifiedResp.splitOn "\"generation\":2").length > 1

end VerticalPooSpec.Tests.FinancialServices.EvolutionClosureAudit
