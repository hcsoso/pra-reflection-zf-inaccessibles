import TimeTravelZF.TripAgreementProofTreeObjectProof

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
namespace ObjectLift
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {σ τ : Nat → Nat}
open Track.Batch (changeBody changeRight baseAt)
open Cert.Vault.Correspondence (agreement)
open Joint (mask maskPush)
open NumericLift (rebuild terminal castHead castLink pairEq)

theorem identity (A : F) : A.rename id = A := by
  induction A <;> simp only [F.rename, ZF.up_id, id_eq, *]

def liftBindings (y t : Term n) : Bindings Δ id Nat.succ y (Env.extended false y t) := by
  have e := Proof.conjLeft (Env.extendEq (Δ := Δ) false y t)
  exact ⟨rewriteReads (.refl _) e (fun _ => (Env.next _ _ _).symmEq),
    rewriteReads (.refl _) ((mapTwo (Lists.transform (.proj 1)) e (.refl .one)).eqTrans
      (maskPush _ _)) (fun _ => (Env.next _ _ _).symmEq)⟩

def liftOne (a : Term n) (A : F)
    (old : Proof Δ (Context.usable N p s log y (val (form A)) x c)) :
    let v := Env.extended false y a
    Proof Δ (Context.usable N p s log v (val (form A.lift)) x
      (NumericLift.rebuild A.lift v x (Reframe.run y c))) := by
  have link : Proof Δ (agreement (Env.extended false y a) y
      (val (form A.lift)) (val (form A))) :=
    (Library.Partial.Walk.codeEq _ _).eqTrans ((Library.Partial.objectLift y a A).eqTrans
      (Library.Partial.Walk.codeEq _ _).symmEq)
  apply Context.useExact
  refine correct A (liftBindings y a) ?_ ?_
  · rw [identity]; exact link.symmEq
  · rw [identity]; exact Reframe.exactFrame old

def valueAt (y : Term n) (b : Nat) := Term.binary objectAt y (val (lit b))

def instanceBindings (b : Nat) (inside : Proof Δ (inRange (Env.obj y) (val (lit b)))) :
    Bindings Δ (ZF.push b id) id y (Env.extended false y (valueAt y b)) := by
  have e := Proof.conjLeft (Env.extendEq (Δ := Δ) false y (valueAt y b))
  have pos : Proof Δ (.eq (val (lit b)) (.numeral b)) := numeralEquation args _
  have key := (Env.objectEq (Δ := Δ) y (val (lit b))).eqTrans (mapTwo getDefault (.refl _) pos)
  have marked := (mapTwo getDefault (.refl (mask (Env.obj y))) pos.symmEq).eqTrans (Joint.marked inside)
  refine ⟨rewriteReads (.refl _) e ?_, rewriteReads (.refl _)
    ((mapTwo (Lists.transform (.proj 1)) e (.refl .one)).eqTrans (maskPush _ _)) ?_⟩
  · intro i
    cases i
    · exact key.symmEq.eqTrans (Env.first _ _).symmEq
    · exact (Env.next _ _ _).symmEq
  · intro i
    cases i
    · exact marked.eqTrans (Env.first _ _).symmEq
    · exact (Env.next _ _ _).symmEq

def instanceBody (A : F) (b : Nat) (inside : Proof Δ (inRange (Env.obj y) (val (lit b))))
    (old : Proof Δ (Context.usable N p s log y (val (form (A.inst b))) x c)) :
    let v := Env.extended false y (valueAt y b)
    Proof Δ (valid N p s log v (val (form A)) x (NumericLift.rebuild A v x (Reframe.run y c))) := by
  have link : Proof Δ (agreement y (Env.extended false y (valueAt y b))
      (val (form (A.inst b))) (val (form A))) :=
    (Library.Partial.Walk.codeEq _ _).eqTrans
      ((Library.Partial.renameLabel (Proof.conjRight (Env.extendEq false y (valueAt y b))).symmEq
        0 (ZF.push b id) A).eqTrans (Library.Partial.Walk.codeEq _ _).symmEq)
  have out := correct A (instanceBindings b inside) (by rw [identity]; exact link) (Reframe.exactFrame old)
  rw [identity] at out
  exact out
end ObjectLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
