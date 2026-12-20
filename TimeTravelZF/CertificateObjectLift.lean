import TimeTravelZF.CertificateRenameProof

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ObjectCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer
open TreeScan hiding enter ctx
open TreeScan.Library.Encode (val)
open TreeScan.Travel.Inputs TreeScan.Travel.Agreement
open Pattern (eval consEval)
open RootCut (four)
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Script.Counter (matrixCode block bindRev omegaCode)
open TupleCode (loop advance enter first rest firstEval restEval params save run runEval
  binaryEval call callEq predEval fourEval)
open EmbeddedCode (sameP sameValue matrixValue leastValue)
variable {m : Nat}
open TupleCode (ctx stack zeroEval packParams)
open Lowering
open InstanceCode (Slots)
open GroupCode (opEq operation unaryEval deny denyEq cutEq varEq)
open Aux
variable {k j d : Nat} {xs todo : List (Term n)}
open ChainCode (translate translateEq)
variable {r : Nat} {ρ : Fin r → Nat} {u : Term r} {B : F} {g : Term n} {s : Nat}

def init (j : Nat) (B : F) (g : Term n) (s : Nat) := params j (formulaCode B) (term g) s
def dec (x : Term n) := Term.unary .pred (first x)
def objs (x : Term n) := Term.binary (AuxCode.wrap 10) (dec x) (first (rest x))
def under (x : Term n) := Term.ternary RenameCode.rename (objs x) .one (first x)
def opened (x : Term n) := Term.ternary RenameCode.rename (objs x) .zero (dec x)
def lhs (x : Term n) := translate .zero (under x) .zero
def rhs (x : Term n) := translate .zero (opened x) .zero

theorem ternaryEval (ρ : Fin n → Nat) (p : Program 3) (a b c : Term n) :
    eval ρ (.ternary p a b c) = p.eval (three (eval ρ a) (eval ρ b) (eval ρ c)) := rfl
theorem decEq (h : eval ρ u = init (j+1) B g s) : eval ρ (dec u) = j := by
  rw [dec,predEval,firstEval,h,init,params,fstNode,Nat.add_sub_cancel]
theorem objsEq (h : eval ρ u = init (j+1) B g s) :
    eval ρ (objs u) = formulaCode (Matrix.objects j B) := by
  rw [objs,binaryEval,decEq h,firstEval,restEval,h,init,params,sndNode,fstNode,AuxCode.objectsEq]
theorem underEq (h : eval ρ u = init (j+1) B g s) :
    eval ρ (under u) = formulaCode (Specialize.inside B j) := by
  rw [under,ternaryEval,objsEq h,firstEval,h,init,params,fstNode]
  exact RenameCode.innerEq _ _
theorem openedEq (h : eval ρ u = init (j+1) B g s) :
    eval ρ (opened u) = formulaCode ((Specialize.inside B j).inst j) := by
  rw [Specialize.step,opened,ternaryEval,objsEq h,decEq h,show eval ρ .zero = 0 from rfl,RenameCode.stageEq]

theorem lhsEq (sk : Slots 0 xs) (len : B.num ≤ xs.length)
    (h : eval ρ u = init (j+1) B g s) :
    eval ρ (lhs u) = term (Specialize.formula xs 0 (Specialize.inside B j)) := by
  refine translateEq sk ?_ rfl (underEq h) rfl
  rw [Specialize.inside,RenameCode.width,RenameCode.depth]; exact len
theorem rhsEq (sk : Slots 0 xs) (len : B.num ≤ xs.length)
    (h : eval ρ u = init (j+1) B g s) :
    eval ρ (rhs u) = term (Specialize.formula xs 0 ((Specialize.inside B j).inst j)) := by
  refine translateEq sk ?_ rfl (openedEq h) rfl
  rw [Specialize.step,Specialize.stage,RenameCode.width,RenameCode.depth]; exact len

def slot (x : Term n) := Term.unary Target.numerals (dec x)
theorem slotEq (h : eval ρ u = init (j+1) B g s) :
    eval ρ (slot u) = term (Term.numeral (n := n) j) := by
  rw [slot,unaryEval,decEq h]
  exact Target.numeralEq _ _

end TimeTravelZF.Arithmetic.Certificate.ObjectCode