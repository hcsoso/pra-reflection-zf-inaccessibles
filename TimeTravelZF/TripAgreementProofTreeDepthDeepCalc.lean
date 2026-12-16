import TimeTravelZF.TripAgreementProofTreeDepthDeepObject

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
namespace Deep
open Context (usable)
open Cert (sent)

def returned (log trees ctx ann refs cs f arg c : Term n) :=
  let t := pick ctx ann (neg f)
  let r := pick ctx refs (neg f)
  let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
  state log trees (push (sourceF r) (Links.context r))
    (push (sent (origin t) arg) (Annotation.deps t))
    (push out (Env.get trees (Links.number r)))

/-- The arithmetic return stores an equality proof below the numerical
binder. Its frame must contain the witness that the machine sent. -/
def equalityTree {a b : Num}
    (e : Builds Δ (form (.numEq a b)) (tagTerm 6 f))
    (h : Proof Δ (Truth.witnessed w (val (form (.exN (.numEq a b)))) (Calc.witness k))) :
    Proof Δ (ok (Calc.tree w f k)) := by
  have body := Truth.change (Truth.openEq w (.numEq a b) (x := Calc.witness k)
    (leftField 4 k Calc.unit)) h
  exact make _ _ (.conjIntro (Truth.ofNumber (Encode.tag 11 e) h)
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
      (.impIntro (PRA.under _ (leaf (by decide) (Truth.ofAtom (by decide) e body)))))))

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (guard : Proof Δ (state log trees ctx xs cs))
include old guard

def current : Proof Δ (Truth.checked w ctx xs cs) :=
  checked (Store.current old) (.conjRight guard)

def numericAtom {j : Nat} (kind : j = 6 ∨ j = 7)
    (denied : Proof Δ (mem ctx (neg (tagTerm j f))))
    (entry : Proof Δ (Truth.entry w (tagTerm j f) Calc.unit)) :
    Proof Δ (returned log trees ctx ann refs cs (tagTerm j f) Calc.unit
      (atom w (tagTerm j f) Calc.unit)) :=
  invoke old guard denied (Calc.plain (by omega)) (leaf (by omega) entry)

def calculate {a b : Num} {e : Aux.Equation} (same : Builds Δ (Encode.env Γ) ctx)
    (yes : e.check Γ a b = true)
    (denied : Proof Δ (mem ctx (neg (joinCode 6 (val (num a)) (val (num b)))))) :
    let f := joinCode 6 (val (num a)) (val (num b))
    Proof Δ (returned log trees ctx ann refs cs f Calc.unit (atom w f Calc.unit)) :=
  numericAtom old guard (.inl rfl) denied
    (Truth.ofAtom (by decide) (Encode.tag 6 (Encode.join (Encode.ident _) (Encode.ident _)))
      (Truth.calculation (current old guard) same yes))

def zero {a : Num} (e : Proof Δ (.eq (Truth.value w a) .zero))
    (denied : Proof Δ (mem ctx (neg (Calc.zeroTest (val (num a)))))) :
    let f := Calc.zeroTest (val (num a))
    Proof Δ (returned log trees ctx ann refs cs f Calc.unit (atom w f Calc.unit)) :=
  numericAtom old guard (.inl rfl) denied (Truth.sendZero e)

def pred {a : Num} (e : Proof Δ (nonzeroTerm (Truth.value w a)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (Calc.predBody (val (num a))))))) :
    let d : Term n := pair (.unary liftNumber (val (num a))) Calc.nextVar0
    let f := tagTerm 6 d
    let k := Calc.predValue w (val (num a))
    Proof Δ (returned log trees ctx ann refs cs (tagTerm 11 f) (Calc.witness k)
      (Calc.tree w d k)) := by
  let k := Calc.predValue w (val (num a))
  let d : Term n := pair (.unary liftNumber (val (num a))) Calc.nextVar0
  have tree : Proof Δ (ok (Calc.tree w d k)) :=
    equalityTree (Encode.tag 6 (Encode.join (Shift.quoted a).symmEq
      (Encode.tag 2 (Encode.tag 0 Encode.zero)))) (Truth.predCase e)
  exact invoke old guard denied (Calc.treeValid k) tree

end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
