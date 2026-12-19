import TimeTravelZF.BoundaryTIEmitProof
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

open Cert.Vault.Special
open Track.Batch (noteAt refAt images)

def returned (c w g : Term n) (out : Output n) : Output n :=
  let z := Cert.pointer c
  let t := noteAt z
  let v := Annotation.frame t
  let f := sourceF (refAt z)
  ⟨Cert.sent (Annotation.origin t) out.value,
    Path.Copy.rebuildAt t v f out.value out.tree (Env.obj v) (images z) w g⟩

def received (N p s log c : Term n) (out : Output n) :=
  let z := Cert.pointer c
  let t := noteAt z
  out.correct N p (Mixed.boardFor s t) log (Annotation.frame t) (sourceF (refAt z))

def returnProof (dir : Directory n) (h : Matches Δ w σ xs A.arity)
    (ok : Proof Δ (Witness.supports xs z A))
    (rows : Proof Δ (entries N p s log dir w σ z i A))
    (call : Proof Δ (callback N p s log u f x c))
    (shape : Proof Δ (compatible (quoted σ A) (tl f)))
    (link : Proof Δ (agreement w u (quoted σ A) (tl f))) :
    Proof Δ (received N p s log c (returned c w (quoted σ A) (emit dir w σ z i A))) := by
  let arg := Output.build (emitProof dir A h ok rows)
  exact (arg.send (retarget call shape link)).correct

def direct : Signed.Formula → Bool
  | .atom _ => true
  | .neg _ => false
  | .conj A B => direct A && direct B
  | .ex A => direct A

def noEntries {w z : Term n} {σ : Nat → Num} {i : Nat} (dir : Directory n) (A : Signed.Formula)
    (free : direct A = true) : Proof Δ (entries N p s log dir w σ z i A) := by
  match A with
  | .atom _ => exact .refl _
  | .neg _ => cases free
  | .conj A B =>
    have h := Bool.and_eq_true _ _ |>.mp free
    exact .conjIntro (noEntries dir A h.1) (noEntries dir B h.2)
  | .ex B => exact noEntries dir B free
termination_by structural A

def sendDirect (t : Checked Δ N p s log u f x c w σ (.neg A))
    (h : Matches Δ w σ xs A.arity) (free : direct A = true)
    (ok : Proof Δ (Witness.supports xs z A)) :
    Proof Δ (received N p s log c (returned c w (quoted σ A)
      (emit (fun _ => (.zero,.zero)) w σ z i A))) := by
  have r := t.callback
  exact returnProof _ h ok (noEntries _ A free) (.conjLeft r)
    (.conjLeft (.conjRight r)) (.conjRight (.conjRight r))

end TimeTravelZF.Inaccessible.Induction.NumericBridge
