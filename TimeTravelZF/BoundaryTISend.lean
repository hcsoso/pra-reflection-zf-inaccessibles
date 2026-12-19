import TimeTravelZF.BoundaryTIObjectFree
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
variable {q t r v m : Term n}

/-- The physical return uses the sender's numerical frame. The saved
source may have different syntax or different actual bindings. -/
def retarget (call : Proof Δ (Track.caller N p s log f q t r v m g u (Env.obj u)))
    (shape : Proof Δ (compatible (quoted σ A) g))
    (link : Proof Δ (agreement w u (quoted σ A) g)) :
    Proof Δ (Track.caller N p s log f q t r v m (quoted σ A) w (Env.obj w)) := by
  have same := Links.join (Proof.conjLeft (Proof.conjRight call)) (Signature.reverse shape)
  have code := Proof.conjLeft (Proof.conjRight (Proof.conjRight call))
  exact .conjIntro (.conjLeft call)
    (.conjIntro same (.conjIntro (code.eqTrans link.symmEq) (objectFree same)))

def Built.send (d : Built Δ N p s log w g)
    (call : Proof Δ (Track.caller N p s log f q t r v m g w (Env.obj w))) :
    Built Δ N p (Mixed.boardFor s t) log v f :=
  ⟨Cert.sent (Annotation.origin t) d.evidence,
    Path.Copy.rebuildAt t v f d.evidence d.tree (Env.obj v) m w g,
    Path.Copy.receive d.valid call,Deep.receive d.valid call d.deep⟩

def landing (Δ : List (Formula n)) (N p s log c : Term n) :=
  let z := Cert.pointer c
  let t := noteAt z
  Built Δ N p (Mixed.boardFor s t) log (Annotation.frame t) (sourceF (refAt z))

def deliver (t : Checked Δ N p s log u f x c w σ (.neg A))
    (dir : Directory n) (h : Matches Δ w σ xs A.arity)
    (ok : Proof Δ (Witness.supports xs z A))
    (rows : Proof Δ (entries N p s log dir w σ z i A)) :
    landing Δ N p s log c := by
  have call := t.callback
  have actual := retarget (.conjLeft call) (.conjLeft (.conjRight call)) (.conjRight (.conjRight call))
  exact (assemble dir A h ok rows).send actual

end TimeTravelZF.Inaccessible.Induction.NumericBridge
