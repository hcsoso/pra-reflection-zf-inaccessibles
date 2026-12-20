import TimeTravelZF.CertificateOpenCore

set_option autoImplicit false
set_option maxHeartbeats 30000
namespace TimeTravelZF.Arithmetic.Certificate.OpenCode
open Program Stopping Coding PRLogic Scan
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open Matrix (rows objects numbers)
open Rows (represents)
variable {n m k : Nat} {Γ : Ctx} {B : F}

open Pattern (eval consEval numeralEval)
open AddressCode (ctxCode quoted quotedValue label labelEq liftO liftOEq liftN liftNEq)
open TupleCode (loop call first rest firstEval restEval binaryEval params ctx stack
  runEval callEq packParams)
open TreeScan.Travel.Inputs
open Source.Quote (op addr)
variable {j s : Nat} {ρ : Fin n → Nat} {x y a b : Term n} {t : Tree} {p : Part}

namespace Part

def sub : Part → Nat → F → F
  | .number => numbers
  | .object => objects
  | .row => rows

def action : Part → Program 2
  | .number => AuxCode.wrap 11
  | .object => AuxCode.wrap 10
  | .row => AuxCode.rows
def below (p : Part) (i u : Term n) := Term.binary p.action i u
def rep (i : Term n) := Term.binary AuxCode.rep i .zero

theorem belowEq (p : Part) (h : eval ρ x = j) (e : eval ρ y = formulaCode B) :
    eval ρ (p.below x y) = formulaCode (p.sub j B) := by
  rw [Part.below,binaryEval,h,e]
  cases p with
  | number => exact AuxCode.numbersEq j B
  | object => exact AuxCode.objectsEq j B
  | row => exact AuxCode.rowsEq j B

theorem repEq (h : eval ρ x = j) :
    eval ρ (rep x) = formulaCode (represents (.var j) j) := by
  rw [rep,binaryEval,h,AuxCode.repEq]

def push (p : Part) (i u g : Term n) :=
  let v := p.below i u
  match p with
  | .number => cons v (liftN g)
  | .object => cons v (liftO g)
  | .row => cons (rep i) (cons v g)

def instruction (p : Part) (i u : Term n) :=
  let v := quoted (p.below i u)
  match p with
  | .number => label 8 v
  | .object => label 6 v
  | .row => label 3 (AddressCode.pair (quoted (rep i)) v)

theorem pushEq (p : Part) (h : eval ρ x = j) (e : eval ρ y = formulaCode B)
    (g : eval ρ a = ctxCode Γ) :
    eval ρ (p.push x y a) = ctxCode (p.extend j B Γ) := by
  cases p with
  | number => exact AddressCode.extend (belowEq .number h e) (liftNEq g)
  | object => exact AddressCode.extend (belowEq .object h e) (liftOEq g)
  | row => exact AddressCode.extend (repEq h) (AddressCode.extend (belowEq .row h e) g)

def code (p : Part) (j : Nat) (B : F) := program (op (p.step j B (.clash B)))
theorem instructionEq (p : Part) (h : eval ρ x = j) (e : eval ρ y = formulaCode B) :
    eval ρ (p.instruction x y) = p.code j B := by
  cases p with
  | number => exact labelEq 8 (quotedValue (belowEq .number h e))
  | object => exact labelEq 6 (quotedValue (belowEq .object h e))
  | row => exact labelEq 3 (AddressCode.pairEq (quotedValue (repEq h))
      (quotedValue (belowEq .row h e)))

def init (j : Nat) (B : F) (Γ : Ctx) (s : Nat) := params j (formulaCode B) (ctxCode Γ) s
def save (p : Part) (j : Nat) (B : F) (Γ : Ctx) (s : Nat) :=
  node (node (p.code j B) (ctxCode Γ)) s
def history (p : Part) (B : F) : Nat → Ctx → Nat → Nat
  | 0, _, s => s
  | j+1, Γ, s => history p B j (p.extend j B Γ) (p.save j B Γ s)
def descend (p : Part) (x : Term n) :=
  let i := Term.unary .pred (first x)
  let u := first (rest x)
  cons i (cons u (cons (p.push i u (ctx x))
    (cons (cons (p.instruction i u) (ctx x)) (stack x))))
def down (p : Part) := Test.term (p.descend (.var (n := 1) 0))

theorem descendEq (p : Part) (h : eval ρ x = init (j+1) B Γ s) :
    eval ρ (p.descend x) = init j B (p.extend j B Γ) (p.save j B Γ s) := by
  have i : eval ρ (.unary .pred (first x)) = j := by
    rw [TupleCode.predEval,firstEval,h,init,params,Scan.MP.fstNode,Nat.add_sub_cancel]
  have u : eval ρ (first (rest x)) = formulaCode B := by
    rw [firstEval,restEval,h,init,params,Scan.MP.sndNode,Scan.MP.fstNode]
  have g : eval ρ (ctx x) = ctxCode Γ := by
    rw [ctx,firstEval,restEval,restEval,h,init,params,Scan.MP.sndNode,Scan.MP.sndNode,Scan.MP.fstNode]
  simp only [descend,consEval,pushEq p i u g,instructionEq p i u,i,u,g,stack,
    restEval,h,init,params,Scan.MP.sndNode,save]

theorem downEq (p : Part) (B : F) (j : Nat) (Γ : Ctx) (s : Nat) :
    loop p.down j (init j B Γ s) = init 0 B (p.finish B j Γ) (p.history B j Γ s) := by
  induction j generalizing Γ s with
  | zero => rfl
  | succ j ih =>
    have e : call p.down (init (j+1) B Γ s) =
        init j B (p.extend j B Γ) (p.save j B Γ s) := by
      rw [down,callEq]
      exact descendEq p rfl
    rw [TupleCode.enter,e,ih,history,finish]

end Part
end TimeTravelZF.Arithmetic.Certificate.OpenCode