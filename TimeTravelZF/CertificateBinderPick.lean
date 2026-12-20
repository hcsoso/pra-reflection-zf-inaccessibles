import TimeTravelZF.CertificateBinderReader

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

def takeTree (C : F) (Γ : Ctx) (u v : Tree) :=
  Tree.cut C.ex (.witness C (.keep (C :: Γ.map F.lift) u)) v
def provideTree (i : Num) (Γ : Ctx) (t : Tree) :=
  Tree.cut (supply i 0)
    (openTree (.mem 0 1) (.row i 0) (supply i 0 :: Γ)
      (.keep (.mem 0 1 :: .row i 0 :: Γ.map F.lift) t)) (.bankSupply 0 i)
def supplyTree (i : Num) (Γ : Ctx) :=
  takeTree (.bank 0) Γ
    (provideTree i (.bank 0 :: Γ.map F.lift) (.instanceAt (.row i 0) 0 (.clash (.row i 0)))) .bankExists
def rowTree (i : Num) (Γ : Ctx) (t : Tree) :=
  takeTree (.row i 0) Γ t (supplyTree i ((F.row i 0).ex.neg :: Γ))

theorem bankEq (p : Der (n+1) m (.bank 0 :: Γ.map F.lift)) :
    (withBank p).erase = takeTree (.bank 0) Γ p.erase .bankExists := by
  unfold withBank takeTree
  simp only [Der.erase,banks]

theorem provideEq (hb : 0 < n) (hi : width i ≤ m) (h : F.bank 0 ∈ Γ)
    (p : Der (n+1) m (.mem 0 1 :: .row i 0 :: Γ.map F.lift)) :
    (Der.withRow hb hi h p).erase = provideTree i Γ p.erase := by
  unfold Der.withRow Der.withSupply provideTree
  simp only [Der.erase,openBoth,openTree]
  rfl

theorem rowEq (hi : width i ≤ m)
    (p : Der (n+1) m (.row i 0 :: Γ.map F.lift)) :
    (chooseRow hi p).erase = rowTree i Γ p.erase := by
  unfold chooseRow rowTree supplyTree takeTree
  simp only [Der.erase,bankEq,provideEq]
  rfl

def pickTree (i : Num) (Γ : Ctx) (u v : Tree) :=
  rowTree i Γ (.cut (represents i 0) (.keep (represents i 0 :: Γ.map F.lift) u) v)

theorem pickEq (hi : width i ≤ m)
    (p : Der (n+1) m (represents i 0 :: Γ.map F.lift)) :
    (chooseRep hi p).erase = pickTree i Γ p.erase
      (rowRep (m := m) (Nat.succ_pos n)
        (Γ := (represents i 0).neg :: .row i 0 :: Γ.map F.lift)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)).erase := by
  unfold chooseRep pickTree
  rw [rowEq]
  simp only [Der.erase]

def pickFor (i : Num) (C : F) (Γ : Ctx) (u v : Tree) :=
  pickTree i Γ (.instanceAt (C.rename (ZF.up Nat.succ)) 0 u) v

theorem forEq (hi : width i ≤ m) (b : C.ex.neg ∈ Γ)
    (p : Der (n+1) m (C.neg :: represents i 0 :: Γ.map F.lift)) :
    (chooseFor hi b p).erase = pickFor i C Γ p.erase
      (rowRep (m := m) (Nat.succ_pos n)
        (Γ := (represents i 0).neg :: .row i 0 :: Γ.map F.lift)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)).erase := by
  unfold chooseFor pickFor
  rw [pickEq]
  simp only [Der.erase]
  rw [eraseMpr]
  rw [Der.cancel]

end TimeTravelZF.Arithmetic.Certificate.BinderCode