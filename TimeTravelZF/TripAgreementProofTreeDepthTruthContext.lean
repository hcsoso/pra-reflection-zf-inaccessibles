import TimeTravelZF.TripAgreementProofTreeDepthTruthEntry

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

namespace Truth
open Library.Partial.Walk (code opened)
open Cert.Vault.Correspondence (agreement)

def checked (w ctx xs cs : Term n) := Inputs.aligned test w ctx xs cs

def empty (w : Term n) : Proof Δ (checked w .zero .zero .zero) := Inputs.initial _ _
def add (old : Proof Δ (checked w ctx xs cs)) (h : Proof Δ (entry w f x)) :
    Proof Δ (checked w (push f ctx) (push x xs) (push c cs)) :=
  Inputs.extend old (give h)

def restrict (old : Proof Δ (checked w ctx xs cs)) (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (checked w g (Reindex.subset ctx g xs) (Reindex.subset ctx g cs)) :=
  Inputs.keep old sub

def move (e : Proof Δ (.eq (Env.nums w) (Env.nums v))) (old : Proof Δ (checked w ctx xs cs)) :
    Proof Δ (checked v ctx xs cs) := by
  refine Inputs.build (.conjLeft old) (.conjLeft (.conjRight old)) (.impIntro ?_)
  exact give (reframe (PRA.under _ e) (take (Inputs.atRow (PRA.under _ old) assumeEq)))

def select (old : Proof Δ (checked w ctx xs cs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (entry w f (pick ctx xs f)) :=
  take (.conjRight (.conjRight (Inputs.select old hit)))

def lookup (old : Proof Δ (checked w ctx xs cs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (entry w f (Exit.get ctx xs f)) :=
  cast (.refl _) (Exit.getEq (Proof.conjLeft (Inputs.select old hit))).symmEq (select old hit)

def equations (old : Proof Δ (checked w ctx xs cs)) (same : Builds Δ (Encode.env Γ) ctx) :
    Library.Eval.Equations Δ Γ (Library.Eval.frame w) := by
  intro a b hit
  have present := memberBridge (presentAt same hit (Encode.ident (form (.numEq a b))))
  have h := readEq (change (closeEq w a b) (Proof.conjLeft (select old present)))
  exact (Library.Eval.frameEq w a).symmEq.eqTrans (h.eqTrans (Library.Eval.frameEq w b))

def sound (old : Proof Δ (checked w ctx xs cs)) (same : Builds Δ (Encode.env Γ) ctx) :
    Proof Δ (Library.Eval.sound w ctx) :=
  Cert.Vault.Rows.rewrite same same same (Cert.Vault.NumericRows.build Γ (equations old same))

def calculation {a b : Num} {e : Aux.Equation}
    (old : Proof Δ (checked w ctx xs cs)) (same : Builds Δ (Encode.env Γ) ctx)
    (ok : e.check Γ a b = true) :
    Proof Δ (holds w (val (form (.numEq a b)))) :=
  equation (Library.Eval.frameCalculation (equations old same) ok)

def comparison {a b : Num} (old : Proof Δ (checked w ctx xs cs))
    (same : Builds Δ (Encode.env Γ) ctx) (hit : F.lt a b ∈ Γ) :
    Proof Δ (Internal.lower (value w b) (.unary .succ (value w a))) :=
  readLt (change (closeLt _ _ _) (.conjLeft
    (select old (memberBridge (presentAt same hit (Encode.ident _))))))

def fromGap {a b : Num} (old : Proof Δ (checked w ctx xs cs))
    (same : Builds Δ (Encode.env Γ) ctx) (hit : Aux.gap a b ∈ Γ) :
    Proof Δ (holds w (val (form (.lt a b)))) := by
  have h := select old (memberBridge (presentAt same hit (Encode.ident _)))
  have e := Encode.tag (Δ := Δ) 11 (Encode.ident
    (form (.numEq (.add (subTerm nextVar a) (.succ (.var 0))) (subTerm nextVar b))))
  exact readGap (.impElim (.conjRight h) ((mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _)))
end Truth
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
