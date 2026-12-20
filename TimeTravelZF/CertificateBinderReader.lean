import TimeTravelZF.CertificateBinderRead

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

def ReadAux (r : Term 3) :=
  ∀ {n m k : Nat} {Γ : Ctx} {A : Signed.Formula}
    (e : leastInductive (k+1) ∈ indexF.neg :: openedCtx k A Γ)
    (y : belongsAt 0 (k+1) ∈ indexF.neg :: openedCtx k A Γ) (j : Nat),
    eval (three (state false k (.ex A) Γ) j 0) r =
      program (addr (memberIndex (m := m) (Nat.succ_pos n) e y
        (List.mem_cons_self ..)).erase (indexF.neg :: openedCtx k A Γ))

def reader (r : Term 3) := reading (.var 0) (.var 1) r
theorem readerEq {r : Term 3} (h : ReadAux r)
    (hl : leastInductive k ∈ Γ) (a : object k (.ex A) ∈ Γ)
    (b : (numeric Signed.Term.var (.ex A)).neg ∈ Γ)
    (p : Der (n+1) (m+1) (rep :: object (k+1) A ::
      (numeric (under Signed.Term.var) A).neg :: (Γ.map F.lift).map F.liftN)) :
    Wraps (reader r) false k A Γ p.erase (readBinder hl a b p).erase := by
  obtain ⟨e,y,hp⟩ := readErase hl a b p
  rw [hp]
  exact readingEq (tEq _ _ _) (aEq _ _ _) (h (n := n) (m := m) e y _)

end TimeTravelZF.Arithmetic.Certificate.BinderCode