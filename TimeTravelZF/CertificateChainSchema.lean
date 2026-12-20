import TimeTravelZF.CertificateAuxBody

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ChainCode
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

theorem bodyNum (A : Signed.Formula) (ok : A.arity ≤ m) :
    (Specialize.body A m).num ≤ m :=
  (Matrix.rowsFit (Matrix.payloadFit A ok) (Nat.le_succ _) (Nat.le_refl _)).2

theorem baseNum (A : Signed.Formula) (ok : A.arity ≤ m) :
    (Specialize.base A m).num ≤ m := by
  have b : (Specialize.body A m).Fits (0+(m+1)) m := by
    rw [Nat.zero_add]
    exact Matrix.rowsFit (Matrix.payloadFit A ok) (Nat.le_succ _) (Nat.le_refl _)
  exact (Matrix.objectsFit b).2

theorem schemaNum (A : Signed.Formula) (ok : A.arity ≤ m) (h : m ≤ k+j) :
    (Specialize.schema A m j).num ≤ k := by
  have t : (Specialize.base A m).Fits 0 (k+j) :=
    ⟨Specialize.closedSchema A ok 0,Nat.le_trans (baseNum A ok) h⟩
  exact (Matrix.numbersFit t).2

def translate (u a d : Term n) :=
  Term.binary Substitution.raise u (.binary InstanceCode.formulaP a d)

variable {r : Nat} {ρ : Fin r → Nat} {u a t : Term r}
theorem translateEq {B : F} (sk : Slots k xs) (fit : B.num ≤ xs.length + d)
    (hu : eval ρ u = k) (ha : eval ρ a = formulaCode B) (ht : eval ρ t = d) :
    eval ρ (translate u a t) = term (Specialize.formula xs d B) := by
  rw [translate,binaryEval,binaryEval,hu,ha,ht]
  exact InstanceCode.formulaEq sk B fit

def dec (x : Term n) := Term.unary .pred (first x)
def schema (x : Term n) := Term.binary (AuxCode.wrap 11) (dec x) (first (rest x))
def lhs (x : Term n) := translate (first x) (schema x) .one
def rhs (x : Term n) := translate (dec x) (schema x) .zero
def variableCode (x : Term n) := cons .zero (first x)

def init (j : Nat) (A : Signed.Formula) (m : Nat) (g : Term n) (s : Nat) :=
  params j (formulaCode (Specialize.base A m)) (term g) s

variable {A : Signed.Formula} {g i : Term n} {s : Nat}
theorem indexEq (h : eval ρ u = init (j+1) A m g s) : eval ρ (first u) = j+1 := by
  rw [firstEval,h,init,params,fstNode]
theorem decEq (h : eval ρ u = init (j+1) A m g s) : eval ρ (dec u) = j := by
  rw [dec,predEval,indexEq h,Nat.add_sub_cancel]
theorem schemaEq (h : eval ρ u = init (j+1) A m g s) :
    eval ρ (schema u) = formulaCode (Specialize.schema A m j) := by
  rw [schema,binaryEval,decEq h,firstEval,restEval,h,init,params,sndNode,fstNode,AuxCode.numbersEq]
  rfl
theorem lhsEq (ok : A.arity ≤ m) (sk : Slots (j+1) xs) (len : j+1+xs.length = m)
    (h : eval ρ u = init (j+1) A m g s) :
    eval ρ (lhs u) = term (Specialize.principal A m j xs) :=
  translateEq sk (schemaNum A ok (k := xs.length+1) (j := j) (by omega)) (indexEq h) (schemaEq h) rfl
theorem rhsEq (ok : A.arity ≤ m) (sk : Slots (j+1) xs) (len : j+1+xs.length = m)
    (hi : term i = node 0 (j+1)) (h : eval ρ u = init (j+1) A m g s) :
    eval ρ (rhs u) = term (Specialize.instanceAt A m j xs i) :=
  translateEq (InstanceCode.extend hi sk) (schemaNum A ok (k := (i::xs).length+0)
    (j := j) (by rw [List.length_cons]; omega)) (decEq h) (schemaEq h) rfl

end TimeTravelZF.Arithmetic.Certificate.ChainCode