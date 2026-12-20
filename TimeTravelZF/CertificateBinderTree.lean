import TimeTravelZF.CertificateDescendFinal

set_option autoImplicit false
set_option maxHeartbeats 30000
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

def rep := represents (.var 0) 0
def indexF := hasIndex 0
def openTree (C D : F) (Γ : Ctx) (t : Tree) :=
  Tree.witness (C.conj D) (.unpack C D (.keep (C :: D :: Γ.map F.lift) t))
def labelTree (Γ : Ctx) (t r : Tree) :=
  Tree.cut indexF (.witnessN rep (.keep (rep :: Γ.map F.liftN) t)) r

theorem openedTree (h : (C.conj D).ex ∈ Γ)
    (p : Der (n+1) m (C :: D :: Γ.map F.lift)) :
    (openBoth h p).erase = openTree C D Γ p.erase := rfl

theorem labelTreeEq {i : Nat} (hx : 0 < n) (hl : leastInductive i ∈ Γ)
    (a : belongsAt 0 i ∈ Γ) (p : Der n (m+1) (represents (.var 0) 0 :: Γ.map F.liftN)) :
    (labelMember hx hl a p).erase = labelTree Γ p.erase
      (memberIndex (m := m) hx (List.mem_cons_of_mem _ hl) (List.mem_cons_of_mem _ a)
        (List.mem_cons_self ..)).erase := by
  unfold labelMember labelTree
  dsimp only
  simp only [Der.erase,rep,indexF]

def openedCtx (k : Nat) (A : Signed.Formula) (Γ : Ctx) :=
  belongsAt 0 (k+1) :: object (k+1) A :: Γ.map F.lift
def ask (C : F) (Δ : Ctx) (t : Tree) :=
  Tree.instanceN (C.substN (under nextVar)) (.var 0) (.keep Δ t)
def readTree (k : Nat) (A : Signed.Formula) (Γ : Ctx) (t r : Tree) :=
  openTree (belongsAt 0 (k+1)) (object (k+1) A) Γ
    (labelTree (openedCtx k A Γ)
      (ask (numeric Signed.Term.var A) (below false k A Γ) t) r)

theorem eraseMpr (e : Der n m Γ = Der n m Δ) (p : Der n m Δ) (h : Γ = Δ) :
    (e.mpr p).erase = p.erase := by subst Δ; rfl

set_option maxHeartbeats 80000 in
theorem readErase (hl : leastInductive k ∈ Γ) (a : object k (.ex A) ∈ Γ)
    (b : (numeric Signed.Term.var (.ex A)).neg ∈ Γ)
    (p : Der (n+1) (m+1) (rep :: object (k+1) A ::
      (numeric (under Signed.Term.var) A).neg :: (Γ.map F.lift).map F.liftN)) :
    ∃ (e : leastInductive (k+1) ∈ indexF.neg :: openedCtx k A Γ)
      (y : belongsAt 0 (k+1) ∈ indexF.neg :: openedCtx k A Γ),
      (readBinder hl a b p).erase = readTree k A Γ p.erase
        (memberIndex (m := m) (Nat.succ_pos n) e y (List.mem_cons_self ..)).erase := by
  have e : leastInductive (k+1) ∈ indexF.neg :: openedCtx k A Γ := by
    rw [← leastShift]
    exact List.mem_cons_of_mem _ (upTwo hl)
  refine ⟨e,List.mem_cons_of_mem _ (List.mem_cons_self ..),?_⟩
  unfold readBinder
  rw [openedTree,labelTreeEq]
  dsimp only
  rw [Der.erase]
  unfold readTree
  congr 2
  rw [eraseMpr,eraseMpr]
  · simp only [Der.erase]
    unfold ask below side
    simp only [rep,Matrix.underVar,Bool.not_false,↓reduceIte,reduceCtorEq]
  all_goals simp only [cancelN,List.map_cons,show (object (k+1) A).liftN = object (k+1) A from fixObject ..]

end TimeTravelZF.Arithmetic.Certificate.BinderCode