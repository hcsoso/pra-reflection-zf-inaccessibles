import TimeTravelZF.CertificateAddressContext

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

def app (f : Program 2) (a b : Term n) := Term.binary (combine f) a b
def label (i : Nat) (a : Term n) := app .nodeCode (.numeral (program (lit i))) a
def pair (a b : Term n) := app .pairCode a b
def cell (i : Nat) (a g l r : Term n) :=
  app .nodeCode (pair (.numeral (program (lit i))) (pair a (pack g))) (pair l r)
def nil : Term n := .numeral (program (lit 0))
def one (i : Nat) (a g l : Term n) := cell 1 (label i a) g l nil

theorem appEq (f : Program 2) (h : eval ρ a = program p) (l : eval ρ b = program q) :
    eval ρ (app f a b) = program (f.apply₂ p q) := by rw [app,binaryEval,h,l,combineEq]
theorem labelEq (i : Nat) (h : eval ρ a = program p) :
    eval ρ (label i a) = program (Lowering.fixed i p) :=
  appEq .nodeCode (numeralEval _ _) h
theorem pairEq (h : eval ρ a = program p) (l : eval ρ b = program q) :
    eval ρ (pair a b) = program (mk p q) := appEq .pairCode h l

variable {Γ : Ctx} {u v : Tree}
theorem cellEq {l r : Program 2} (i : Nat) (h : eval ρ a = program p)
    (g : eval ρ b = ctxCode Γ) (hl : eval ρ c = program l) (hr : eval ρ d = program r) :
    eval ρ (cell i a b c d) = program (Lowering.cellP i p (contextP Γ) l r) :=
  appEq .nodeCode (pairEq (numeralEval _ _) (pairEq h (packValue g))) (pairEq hl hr)

theorem oneEq (i : Nat) (h : eval ρ a = program p) (g : eval ρ b = ctxCode Γ)
    (hl : eval ρ c = program q) :
    eval ρ (one i a b c) = program (Lowering.cellP 1 (Lowering.fixed i p) (contextP Γ) q (lit 0)) :=
  cellEq _ (labelEq _ h) g hl (numeralEval _ _)

variable {A B : F}
def witness (a g l : Term n) := one 6 (quoted a) g l
def witnessN (a g l : Term n) := one 8 (quoted a) g l
def unpack (a b g l : Term n) := one 3 (pair (quoted a) (quoted b)) g l
theorem witnessEq (h : eval ρ a = formulaCode A) (g : eval ρ b = ctxCode Γ)
    (l : eval ρ c = program (addr u (A :: Γ.map F.lift))) :
    eval ρ (witness a b c) = program (addr (.witness A u) Γ) :=
  oneEq 6 (quotedValue h) g l
theorem witnessNEq (h : eval ρ a = formulaCode A) (g : eval ρ b = ctxCode Γ)
    (l : eval ρ c = program (addr u (A :: Γ.map F.liftN))) :
    eval ρ (witnessN a b c) = program (addr (.witnessN A u) Γ) :=
  oneEq 8 (quotedValue h) g l
theorem unpackEq (h : eval ρ a = formulaCode A) (k : eval ρ b = formulaCode B)
    (g : eval ρ c = ctxCode Γ) (l : eval ρ d = program (addr u (A::B::Γ))) :
    eval ρ (unpack a b c d) = program (addr (.unpack A B u) Γ) :=
  oneEq 3 (pairEq (quotedValue h) (quotedValue k)) g l

end TimeTravelZF.Arithmetic.Certificate.AddressCode