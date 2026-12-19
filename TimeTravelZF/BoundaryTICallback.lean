import TimeTravelZF.BoundaryTISelect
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

open Inputs
open Track.Batch (noteAt refAt images)
def callback (N p s log u f x c : Term n) :=
  let z := Cert.pointer c
  let t := noteAt z
  let r := refAt z
  Track.caller N p s log (sourceF r) x t r (Annotation.frame t) (images z) (tl f) u (Env.obj u)

/-- Recover the exact incoming caller. The arithmetic argument is
sent in the direction opposite to that of the denial. -/
def Checked.callback (t : Checked Δ N p s log u f x c w σ (.neg A)) :
    Proof Δ (.conj (NumericBridge.callback N p s log u f x c)
      (.conj (compatible (quoted σ A) (tl f)) (agreement w u (quoted σ A) (tl f)))) := by
  have e : Proof Δ (.eq (quoted σ (.neg A)) (tagTerm 8 (quoted σ A))) :=
    Encode.tag 8 (ident _)
  have raw := Links.join t.shape (Links.formulaEq e)
  have eq := tagShape (Inspect.expose raw)
  have link : Proof Δ (agreement u w f (tagTerm 8 (quoted σ A))) :=
    t.link.eqTrans (mapTwo (Partial.Walk.run true) e (.refl _))
  have body := Proof.impElim (Cert.Vault.Dynamic.deniedLink raw link) (headEq _ _)
  exact .conjIntro (ProofTree.denial (t.cast eq).tree)
    (.conjIntro (Signature.reverse (Links.join (Links.peel raw (headEq _ _)) (Links.formulaEq (tailEq _ _))))
      ((mapTwo (Partial.Walk.run true) (tailEq _ _).symmEq (.refl _)).eqTrans body))

end TimeTravelZF.Inaccessible.Induction.NumericBridge
