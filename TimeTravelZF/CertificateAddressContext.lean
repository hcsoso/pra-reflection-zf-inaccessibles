import TimeTravelZF.CertificateLiftNumber

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AddressCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open Source.Quote (form lit num mk)
open SourceProgram (P)
open Pattern (eval)
variable {m : Nat}
open SourceProgram (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq mkEq literal literalEq)
open Aux ZF.Bisimulation
open Script.Counter (matrixCode block bindRev omegaCode)
open Source.Quote (contextP addr)
open GroupCode (unaryEval)
open TupleCode (binaryEval)
open Pattern (numeralEval consEval)
variable {r : Nat} {ρ : Fin n → Nat} {a b c d : Term n} {p q : Program 2}

def ctxCode (Γ : Ctx) := listCode formulaCode Γ
def mapStep (f : Program 1) := nodeCode.apply₂ (f.apply₁ (.proj 0 : Program 3)) (.proj 1)
def mapCtx (f : Program 1) := Lists.fold (.zero 1) (mapStep f)
theorem mapEq (f : Program 1) (g : F → F)
    (h : ∀ A, f.eval (Fin.cases (formulaCode A) Fin.elim0) = formulaCode (g A)) (Γ : Ctx) :
    (mapCtx f).eval (two (ctxCode Γ) 0) = ctxCode (Γ.map g) := by
  unfold mapCtx ctxCode
  induction Γ with
  | nil => rw [listCode_nil,Lists.fold_nil]; rfl
  | cons A Γ ih =>
    rw [listCode_cons,Lists.fold_cons,ih,mapStep,app₂,eval_nodeCode,app₁,project,first₃,
      project,second₃,h,List.map_cons,listCode_cons]

def combine (f : Program 2) := SourceProgram.binary (program f) (.proj 0) (.proj 1)
theorem combineEq (f p q : Program 2) :
    (combine f).eval (two (program p) (program q)) = program (f.apply₂ p q) := by
  rw [combine,SourceProgram.binaryEq,project,project,first₂,last₂,SourceProgram.appCodeEq]
def packStep := (combine .nodeCode).apply₂ (quote.apply₁ (.proj 0 : Program 3)) (.proj 1)
def packCtx := Lists.fold (constNat 1 (program (lit 0))) packStep

theorem packEq (Γ : Ctx) :
    packCtx.eval (two (ctxCode Γ) 0) = program (contextP Γ) := by
  unfold packCtx ctxCode
  induction Γ with
  | nil => rw [listCode_nil,Lists.fold_nil,eval_constNat]; rfl
  | cons A Γ ih =>
    rw [listCode_cons,Lists.fold_cons,ih,packStep,app₂,app₁,project,first₃,project,second₃,
      quoteEq,combineEq]
    rfl

def liftO (x : Term n) := Term.binary (mapCtx LiftNumber.obj) x .zero
def liftN (x : Term n) := Term.binary (mapCtx LiftNumber.number) x .zero
def pack (x : Term n) := Term.binary packCtx x .zero
def quoted (x : Term n) := Term.unary quote x

variable {Γ : Ctx} {A : F}
theorem liftOEq (h : eval ρ a = ctxCode Γ) : eval ρ (liftO a) = ctxCode (Γ.map F.lift) := by
  rw [liftO,binaryEval,h,show eval ρ .zero = 0 from rfl,mapEq _ _ LiftNumber.objEq]
theorem liftNEq (h : eval ρ a = ctxCode Γ) : eval ρ (liftN a) = ctxCode (Γ.map F.liftN) := by
  rw [liftN,binaryEval,h,show eval ρ .zero = 0 from rfl,mapEq _ _ LiftNumber.numberEq]
theorem packValue (h : eval ρ a = ctxCode Γ) : eval ρ (pack a) = program (contextP Γ) := by
  rw [pack,binaryEval,h,show eval ρ .zero = 0 from rfl,packEq]
theorem quotedValue (h : eval ρ a = formulaCode A) :
    eval ρ (quoted a) = program (form A) := by
  rw [quoted,unaryEval,h]
  exact quoteEq _
theorem extend (h : eval ρ a = formulaCode A) (l : eval ρ b = ctxCode Γ) :
    eval ρ (cons a b) = ctxCode (A::Γ) := by
  rw [consEval,h,l]; rfl

end TimeTravelZF.Arithmetic.Certificate.AddressCode