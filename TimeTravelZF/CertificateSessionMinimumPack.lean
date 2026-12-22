import TimeTravelZF.CertificateSessionMinimumSeeded
import TimeTravelZF.CertificateSessionMinimumTailPorts
import TimeTravelZF.CertificateScreenInspection

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody.Opaque (Codes)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open PathFold.Packed.Vector (pack programFor)
open Uniform.Fields (ordinaryCode)
open Uniform.Fields.Searches (Installed data)
open ScannerCode (fixedP)
open Pattern (Slots)
variable {m n : Nat} {Δ : List (Formula 2)} {xs : Term 2}
set_option maxHeartbeats 350000
set_option maxRecDepth 5000

def input := pack (Term.var : Fin 2 → Term 2)

def Represents (Δ : List (Formula 2)) (xs : Term 2) (f : Program 2) (x : Term 2) :=
  Proof Δ (.eq (.binary f xs input) x)

def read (t : Term 2) : Program 2 := (programFor t).apply₁ (.proj 1)

theorem idSub (t : Term n) : t.subst Term.var = t := by
  induction t with
  | var => rfl
  | app f v ih =>
    simp only [Term.subst,ih]

def readEq (t : Term 2) : Represents Δ xs (read t) t := by
  have h := PathFold.Packed.Vector.recover (Δ := Δ) t Term.var
  rw [idSub] at h
  exact (unaryComp (programFor t) (.proj 1) (slots xs input) (.equation (.proj 1 _))).eqTrans h

variable {x y : Term 2} {f g : Program 2}

def join (t : Term 2) (f g : Program 2) := (Test.term t).apply₂ f g

def joinEq (t : Term 2) (a : Represents Δ xs f x) (b : Represents Δ xs g y) :
    Represents Δ xs (join t f g) (t.subst (slots x y)) :=
  (binaryComp (Test.term t) f g (slots xs input) a b).eqTrans (Test.termEq (slots x y) t)

def bundle : {n : Nat} → (Fin n → Program 2) → Program 2
  | 0, _ => .zero 2
  | n+1, v => Program.pairCode.apply₂ (v 0) (bundle (n := n) (fun i => v i.succ))

def bundleEq {v : Fin n → Program 2} {u : Fin n → Term 2}
    (h : ∀ i, Represents Δ xs (v i) (u i)) : Represents Δ xs (bundle v) (pack u) := by
  induction n with
  | zero => exact .equation (.zero _)
  | succ n ih =>
    exact binaryComp Program.pairCode _ _ (slots xs input) (h 0)
      (ih (v := fun i => v i.succ) (u := fun i => u i.succ) (fun i => h i.succ))

def guarded (f : Program 2) := join (RootCode.gate (.var 0)) f f
def guardEq (h : Represents Δ xs f x) : Represents Δ xs (guarded f) (RootCode.gate x) := by
  have e := joinEq (RootCode.gate (.var 0)) h h
  simp only [RootCode.gate,RootCode.guardTerm,Term.subst_ternary,Term.subst_binary,
    Term.subst_one,numberSubst,Term.subst] at e
  exact e

def legacy (k : Nat) (f : Program 2) := join (GateCode.wrap k (.var 0)) f f
def legacyEq (k : Nat) (h : Represents Δ xs f x) :
    Represents Δ xs (legacy k f) (GateCode.wrap k x) := by
  have e := joinEq (GateCode.wrap k (.var 0)) h h
  simp only [GateCode.wrap,GateCode.insert,GateCode.checked,GateCode.select,GateCode.less,
    GateCode.threeArgs,GateCode.app,cons,Term.subst_binary,numberSubst,Term.subst] at e
  exact e

def select (f g : Program 2) := join (GateCode.select 1 (.var 0) (.var 0) (.var 1)) f g
def selectEq (a : Represents Δ xs f x) (b : Represents Δ xs g y) :
    Represents Δ xs (select f g) (GateCode.select 1 x x y) := by
  have e := joinEq (GateCode.select 1 (.var 0) (.var 0) (.var 1)) a b
  simp only [GateCode.select,GateCode.less,GateCode.threeArgs,GateCode.app,cons,
    Term.subst_binary,numberSubst,Term.subst] at e
  exact e

def service (k : Nat) (f : Program 2) :=
  join (ordinaryCode k {scan := .zero,ticket := .zero,reply := .zero,unary := fun _ => .var 0,minimumArity := 0}) f f

def serviceEq (k : Nat) (P : Slot.Ports) (a : Represents Δ xs f (P.unary 0)) :
    Represents Δ xs (service k f) (ordinaryCode k P) := by
  let Q : Slot.Ports := {P with unary := fun _ => .var 0}
  have e := joinEq (ordinaryCode k Q) a a
  simp only [ordinaryCode,GateCode.select,GateCode.less,GateCode.threeArgs,GateCode.app,
    RootCode.gate,RootCode.guardTerm,Term.subst_ternary,Term.subst_one,fixedP,
    cons,Term.subst_binary,numberSubst,Q,Term.subst] at e
  exact e

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
