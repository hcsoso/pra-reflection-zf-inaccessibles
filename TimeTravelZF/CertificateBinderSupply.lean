import TimeTravelZF.CertificateBinderGive

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.BinderCode
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open ArithTransfer Rows
open Source.Quote (addr)
open Traversal (Rules)
open Aux.Union (tail)
variable {n m k : Nat} {Γ : Ctx} {A B : Signed.Formula} {f : Rules}
open Scan (cons)
open Scan.MP (fstNode sndNode)
open TreeScan.Travel.Inputs
open TupleCode (call first rest firstEval restEval predEval binaryEval)
open Pattern (eval consEval numeralEval)
open Traversal (choose select)
variable {d : Bool} {ρ : Fin n → Nat} {x y z : Term n} {s a b : Nat}
open AddressCode (ctxCode extend one oneEq quoted quotedValue cell cellEq label labelEq pairEq unpack unpackEq)
variable {C D : F} {u v : Tree} {w l r : Term n}

open Descend
open Der (openBoth)
open AddressCode (liftO liftN liftOEq liftNEq pack packValue witness witnessEq witnessN witnessNEq)
variable {Δ : Ctx} {t : Tree}
open F Relation
variable {i : Num}

open Source.Quote (op lit)
def fixed (C : F) : Term n := .numeral (formulaCode C)
def leaf (u : Tree) (g : Term n) :=
  cell 0 (.numeral (program (op u))) g AddressCode.nil AddressCode.nil
def exTerm (a : Term n) := cons (.numeral 10) a
def take (a g l r : Term n) :=
  let h := cons (exTerm a) g
  cut (exTerm a) g (witness a h (keep (cons a (liftO h)) (cons a (liftO g)) l)) r

theorem fixedEq (ρ : Fin n → Nat) (C : F) : eval ρ (fixed C) = formulaCode C :=
  numeralEval _ _
theorem leafEq (u : Tree) (g : eval ρ x = ctxCode Γ) :
    eval ρ (leaf u x) =
      program (Lowering.cellP 0 (op u) (Source.Quote.contextP Γ) (lit 0) (lit 0)) :=
  cellEq 0 (numeralEval _ _) g (numeralEval _ _) (numeralEval _ _)
theorem exEq (a : eval ρ x = formulaCode C) : eval ρ (exTerm x) = formulaCode C.ex := by
  rw [exTerm,consEval,numeralEval,a]; rfl
theorem takeEq (a : eval ρ x = formulaCode C) (g : eval ρ y = ctxCode Γ)
    (e : eval ρ l = program (addr u (C :: Γ.map F.lift)))
    (j : eval ρ r = program (addr v (C.ex.neg :: Γ))) :
    eval ρ (take x y l r) = program (addr (takeTree C Γ u v) Γ) := by
  have b := exEq a
  have h := extend b g
  exact cutEq b g (witnessEq a h (keepEq (extend a (liftOEq h)) (extend a (liftOEq g)) e)) j

def atZero (a g l : Term n) := one 7 (AddressCode.pair (quoted a) (.numeral (program (lit 0)))) g l
theorem atZeroEq (a : eval ρ x = formulaCode C) (g : eval ρ y = ctxCode Γ)
    (e : eval ρ l = program (addr u ((C.inst 0).neg :: Γ))) :
    eval ρ (atZero x y l) = program (addr (.instanceAt C 0 u) Γ) :=
  oneEq 7 (pairEq (quotedValue a) (numeralEval _ _)) g e

def rowGoal (i : Num) (g : Term n) :=
  double (fixed (.mem 0 1)) (fixed (.row i 0)) (liftO g)
def provide (i : Num) (g l : Term n) :=
  let a := fixed (supply i 0)
  let h := cons a g
  cut a g (expose (fixed (.mem 0 1)) (fixed (.row i 0)) h
    (keep (rowGoal i h) (rowGoal i g) l))
    (leaf (.bankSupply 0 i) (cons (deny a) g))
theorem rowGoalEq (i : Num) (g : eval ρ x = ctxCode Γ) :
    eval ρ (rowGoal i x) = ctxCode (.mem 0 1 :: .row i 0 :: Γ.map F.lift) :=
  doubleEq (fixedEq _ _) (fixedEq _ _) (liftOEq g)
theorem provideEqCode (g : eval ρ x = ctxCode Γ)
    (e : eval ρ l = program (addr u (.mem 0 1 :: .row i 0 :: Γ.map F.lift))) :
    eval ρ (provide i x l) = program (addr (provideTree i Γ u) Γ) := by
  have a := fixedEq ρ (supply i 0)
  have h := extend a g
  exact cutEq a g (exposeEq (fixedEq _ _) (fixedEq _ _) h
    (keepEq (rowGoalEq i h) (rowGoalEq i g) e))
      (leafEq (.bankSupply 0 i) (extend (denyEq a) g))

def supplyTerm (i : Num) (g : Term n) :=
  let bank := fixed (.bank 0)
  let h := cons bank (liftO g)
  let j := rowGoal i h
  let a := fixed (.row i 0)
  take bank g
    (provide i h (atZero a j (leaf (.clash (.row i 0)) (cons (deny a) j))))
    (leaf .bankExists (cons (deny (exTerm bank)) g))

theorem supplyEq (i : Num) (g : eval ρ x = ctxCode Γ) :
    eval ρ (supplyTerm i x) = program (addr (supplyTree i Γ) Γ) := by
  have b := fixedEq ρ (.bank 0)
  have h := extend b (liftOEq g)
  have j := rowGoalEq i h
  have a := fixedEq ρ (.row i 0)
  exact takeEq b g (provideEqCode h (atZeroEq a j
    (leafEq (.clash (.row i 0)) (extend (denyEq a) j))))
    (leafEq .bankExists (extend (denyEq (exEq b)) g))

end TimeTravelZF.Arithmetic.Certificate.BinderCode