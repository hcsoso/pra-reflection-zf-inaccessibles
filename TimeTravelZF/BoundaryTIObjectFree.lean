import TimeTravelZF.BoundaryTIAssemble
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}
open ObjectWalk

/-- Shape compatibility with a numerical formula removes all object
conditions, including those in the mask test. -/
def changeCompare (l : Proof Δ (.eq f a)) (r : Proof Δ (.eq g b))
    (h : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare a b s x y) :=
  (mapTwo (paramCourse ObjectWalk.step)
    (mapTwo .pairCode (mapTwo .pairCode l l) (mapTwo .pairCode r r))
    (mapTwo .pairCode l (.refl _))).symmEq.eqTrans h

def testCompare {j : Nat} (lo : 5 < j+1) (hi : j+1 < 8)
    (e : Proof Δ (.eq g (tagTerm (j+1) b))) (same : Proof Δ (compatible f g)) :
    Proof Δ (ObjectWalk.compare f g s x y) := by
  have eq := Cert.Vault.Dynamic.reveal (j := j) (Inspect.expose (Links.join same (Links.formulaEq e)))
  exact changeCompare eq.symmEq e.symmEq (makeNumberAtom _ lo hi _ _ _ _ _)

def compareAt {f : Term n} {σ : Nat → Num} (A : Signed.Formula)
    (same : Proof Δ (compatible f (quoted σ A))) :
    Proof Δ (ObjectWalk.compare f (quoted σ A) s x y) := by
  match A with
  | .atom (.eq a b) =>
    exact testCompare (j := 5) (by decide) (by decide)
      (Encode.tag 6 (Encode.join (ident (num (subTerm σ a))) (ident (num (subTerm σ b))))) same
  | .atom (.lt a b) =>
    exact testCompare (j := 6) (by decide) (by decide)
      (Encode.tag 7 (Encode.join (ident (num (subTerm σ a))) (ident (num (subTerm σ b))))) same
  | .neg B =>
    have e : Proof Δ (.eq (quoted σ (.neg B)) (tagTerm 8 (quoted σ B))) := Encode.tag 8 (ident _)
    have raw := Links.join same (Links.formulaEq e)
    have eq := tagShape (Inspect.expose raw)
    have body := Links.join (Links.peel raw (headEq _ _)) (Links.formulaEq (tailEq _ _))
    exact changeCompare eq.symmEq e.symmEq (Pass.negate (compareAt B body))
  | .conj B C =>
    have e : Proof Δ (.eq (quoted σ (.conj B C)) (joinCode 9 (quoted σ B) (quoted σ C))) :=
      Encode.tag 9 (Encode.join (ident _) (ident _))
    have raw := Links.join same (Links.formulaEq e)
    have eq := Cert.exposePair (Inspect.expose (j := 9) raw)
    have both := Cert.ordered (Links.join (Links.formulaEq eq.symmEq) raw)
    exact changeCompare eq.symmEq e.symmEq
      (Pass.combine (compareAt B (.conjLeft both)) (compareAt C (.conjRight both)))
  | .ex B =>
    have e : Proof Δ (.eq (quoted σ (.ex B)) (tagTerm 11 (quoted (Aux.under σ) B))) :=
      Encode.tag 11 (ident _)
    have raw := Links.join same (Links.formulaEq e)
    have eq := Cert.Transport.numberTag (Inspect.expose raw)
    have body := Signature.unbindNumber (Links.join (Links.formulaEq eq.symmEq) raw)
    exact changeCompare eq.symmEq e.symmEq (Pass.quantifyNumber (compareAt B body))
termination_by structural A

def objectFree (same : Proof Δ (compatible f (quoted σ A))) :
    Proof Δ (ObjectWalk.Joint.valid f (quoted σ A) s x y) :=
  .conjIntro (compareAt A same) (compareAt A same)

end TimeTravelZF.Inaccessible.Induction.NumericBridge
