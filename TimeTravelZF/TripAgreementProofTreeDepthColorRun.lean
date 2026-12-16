import TimeTravelZF.TripAgreementProofTreeDepthColorStep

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
namespace Color
open Ledger (related)

namespace Boards

def run {p : Program 3} {st : Term n} (G : Growth p) (k : Term n)
    (start : Proof Δ (.eq (.ternary p .zero st N) s)) (h : Proof Δ (valid s)) :
    Proof Δ (valid (.ternary p k st N)) := by
  let A := valid (.ternary p (.var 0) (rise st) (rise N))
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)) ?_ ?_
    · simp only [A,valid,board,coherent,Color.valid,Picture.all,archive,dots,Entries.allAt,
        Inputs.passes,Inputs.bad,size,pair,Travel.graph,fst,snd,
        Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact move start h
    · simp only [A,valid,board,coherent,Color.valid,Picture.all,archive,dots,Entries.allAt,
        Inputs.passes,Inputs.bad,size,pair,Travel.graph,fst,snd,
        atSuccessor,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (move (G.step (rise N) (rise st) (.var 0)).2 (birth _ _ (.logical (.premise .zero))))
  simpa only [A,valid,board,coherent,Color.valid,Picture.all,archive,dots,Entries.allAt,
        Inputs.passes,Inputs.bad,size,pair,Travel.graph,fst,snd,
    Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim k all

def draw (N x k : Term n) (h : Proof Δ (valid s)) :
    Proof Δ (valid (output N s x k)) :=
  run growLoop k (loopZero N (mid N s x k)) (run growIns k (beginIns N s x k)
    (transfer (prepareDots N s x k) (prepareSame N s x k) (preparePages N s x k) h))

end Boards
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
