import TimeTravelZF.CertificateBinderTree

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

def keep (g h l : Term n) := one 1 (pack h) g l
def cut (a g l r : Term n) := cell 3 (label 2 (quoted a)) g l r
def conj (a b : Term n) := cons (.numeral 9) (.binary .pairCode a b)
def double (a b g : Term n) := cons a (cons b g)
theorem keepEq (g : eval ρ x = ctxCode Γ) (h : eval ρ y = ctxCode Δ)
    (e : eval ρ l = program (addr u Δ)) :
    eval ρ (keep x y l) = program (addr (.keep Δ u) Γ) :=
  oneEq 1 (packValue h) g e
theorem cutEq (i : eval ρ x = formulaCode C) (g : eval ρ y = ctxCode Γ)
    (a : eval ρ l = program (addr u (C :: Γ)))
    (b : eval ρ r = program (addr v (C.neg :: Γ))) :
    eval ρ (cut x y l r) = program (addr (.cut C u v) Γ) :=
  cellEq 3 (labelEq 2 (quotedValue i)) g a b
theorem conjEq (h : eval ρ x = formulaCode C) (e : eval ρ y = formulaCode D) :
    eval ρ (conj x y) = formulaCode (C.conj D) := by
  rw [conj,consEval,numeralEval,binaryEval,h,e,eval_pairCode]; rfl
theorem doubleEq (h : eval ρ x = formulaCode C) (e : eval ρ y = formulaCode D)
    (g : eval ρ z = ctxCode Γ) : eval ρ (double x y z) = ctxCode (C :: D :: Γ) :=
  extend h (extend e g)

def expose (a b g l : Term n) :=
  let h := cons (conj a b) (liftO g)
  witness (conj a b) g (unpack a b h (keep (double a b h) (double a b (liftO g)) l))
theorem exposeEq (h : eval ρ x = formulaCode C) (e : eval ρ y = formulaCode D)
    (g : eval ρ z = ctxCode Γ) (a : eval ρ l = program (addr u (C :: D :: Γ.map F.lift))) :
    eval ρ (expose x y z l) = program (addr (openTree C D Γ u) Γ) := by
  have t := extend (conjEq h e) (liftOEq g)
  exact witnessEq (conjEq h e) g (unpackEq h e t
    (keepEq (doubleEq h e t) (doubleEq h e (liftOEq g)) a))

def marker : Term n := .numeral (formulaCode rep)
def index : Term n := .numeral (formulaCode indexF)
def marked (g : Term n) := cons marker (liftN g)
def mark (g l r : Term n) :=
  let h := cons index g
  cut index g (witnessN marker h (keep (marked h) (marked g) l)) r
theorem markerEq (ρ : Fin n → Nat) : eval ρ marker = formulaCode rep := numeralEval _ _
theorem indexEq (ρ : Fin n → Nat) : eval ρ index = formulaCode indexF := numeralEval _ _
theorem markedEq (g : eval ρ x = ctxCode Γ) :
    eval ρ (marked x) = ctxCode (rep :: Γ.map F.liftN) := extend (markerEq _) (liftNEq g)
theorem markEq (g : eval ρ x = ctxCode Γ)
    (a : eval ρ l = program (addr u (rep :: Γ.map F.liftN)))
    (b : eval ρ r = program (addr v (indexF.neg :: Γ))) :
    eval ρ (mark x l r) = program (addr (labelTree Γ u v) Γ) := by
  have t := extend (indexEq ρ) g
  exact cutEq (indexEq _) g (witnessNEq (markerEq _) t (keepEq (markedEq t) (markedEq g) a)) b

end TimeTravelZF.Arithmetic.Certificate.BinderCode