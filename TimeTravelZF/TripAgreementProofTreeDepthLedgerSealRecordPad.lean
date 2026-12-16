import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRecordMove

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.Records
variable {tape more : Term n}
variable {bound : Term n}

open Support.Check.Origin (pad padNext blank)
open Color.Boards (castEntries single)

def emptyRow (labels tape N p s log : Term n) :
    Proof Δ (Entries.valid inspect (params labels tape N p s log) .zero) :=
  encode (.impIntro (.absurd (.impElim (branchAssumption _) (.refl _))))

def start (N p : Term n) :
    Proof Δ (valid seedLabels seedLabels N p (Anchor.initial N) .zero) := by
  have eq := (snocCons (Δ := Δ) .zero .zero .zero).eqTrans
    (mapTwo .nodeCode (.refl _) (snocNil _))
  exact castEntries eq.symmEq (Entries.append (single (emptyRow _ _ _ _ _ _)) (emptyRow _ _ _ _ _ _))

def padAll {op : Program 2} (k : Term n) (ok : Proof Δ (Entries.valid op s .zero))
    (h : Proof Δ (Entries.allAt op tape s)) : Proof Δ (Entries.allAt op (pad tape k) s) := by
  let A := Formula.conj (Entries.valid op (rise s) .zero)
    (Entries.allAt op (pad (rise tape) (.var 0)) (rise s))
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,Entries.valid,Entries.allAt,pad,size,pair,Inputs.passes,Inputs.bad,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact .conjIntro ok (castEntries (walkZero blank tape) h)
    · simp only [A,Entries.valid,Entries.allAt,pad,size,pair,Inputs.passes,Inputs.bad,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.conjIntro (.conjLeft (branchAssumption _))
        (castEntries (padNext _ _) (Entries.append (.conjRight (branchAssumption _))
          (.conjLeft (branchAssumption _)))))
  have done : Proof Δ (.conj (Entries.valid op s .zero) (Entries.allAt op (pad tape k) s)) := by
    simpa only [A,Entries.valid,Entries.allAt,pad,size,pair,Inputs.passes,Inputs.bad,
      Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
      Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim k all
  exact .conjRight done

def advance (a k : Term n) (E : Extends (rise labels) (rise next))
    (sync : Proof Δ (.eq (size labels) (Support.clock s))) (board : Proof Δ (Color.Checked.state s))
    (old : Proof Δ (valid labels tape N p s log)) :
    Proof Δ (valid next (Support.Check.Origin.next tape k) N p (output N s a k) log) :=
  padAll _ (emptyRow _ _ _ _ _ _) (padAll _ (emptyRow _ _ _ _ _ _)
    (draw a k E (blankRise tape k) sync board old))

end Seal.Records
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
