import TimeTravelZF.CertificateVaryingInclusion

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying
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

open BinderCode
variable {I : Type} {env : I → Fin n → Nat} {G H : I → Ctx} {U V : I → Tree}

open Der

open Agreement
variable {P Q : I → F} {K : I → Nat}

def bankCtx (Γ : Ctx) := F.bank 0 :: Γ.map F.lift
def insideCtx (Γ : Ctx) := (belongsAt 1 0).neg :: bankCtx Γ
def verifyCtx (Γ : Ctx) := (inductiveSet 0).neg :: insideCtx Γ
def includeCtx (Γ : Ctx) := inductiveSet 0 :: insideCtx Γ

def bankPart (n m : Nat) (Γ : Ctx) (bad : (hasIndex 0).neg ∈ Γ) :=
  bankIndex (n := n+1) (m := m) (Γ := belongsAt 1 0 :: bankCtx Γ)
    (x := 1) (b := 0) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_self ..) (by
      have e := upMem bad
      rw [Rows.liftIndex] at e
      exact tail e)
def inductivePartTree (n m : Nat) (Γ : Ctx) :=
  (isInductive (m := m) (Γ := verifyCtx Γ) (Nat.succ_pos n)
    (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)).erase

def indexTree (n m k : Nat) (Γ : Ctx) (bad : (hasIndex 0).neg ∈ Γ) :=
  takeTree (F.bank 0) Γ
    (.cut (belongsAt 1 0) (bankPart n m Γ bad).erase
      (.cut (inductiveSet 0) (via (k+2) (includeCtx Γ)) (inductivePartTree n m Γ)))
    .bankExists

theorem indexTreeEq (hx : 0 < n) (least : leastInductive (k+1) ∈ Γ)
    (pos : belongsAt 0 (k+1) ∈ Γ) (bad : (hasIndex 0).neg ∈ Γ) :
    (memberIndex (m := m) hx least pos bad).erase = indexTree n m k Γ bad := by
  unfold memberIndex
  rw [bankEq]
  simp only [assertBelongs,Der.erase]
  erw [viaEq]
  rfl

theorem indexUniform (a b : I → Nat) (h : Context env G) (v : Values env K)
    (bad : ∀ j, (hasIndex 0).neg ∈ G j) :
    UniformTree env (fun j => indexTree (a j) (b j) (K j) (G j) (bad j)) := by
  have g : Context env (fun j => bankCtx (G j)) := h.object.add (.bank 0)
  have t : Context env (fun j => insideCtx (G j)) := g.add (belongsAt 1 0).neg
  have y : UniformTree env (fun j => (bankPart (a j) (b j) (G j) (bad j)).erase) := by
    exact bankIndexTree (fun j => a j+1) b (g.add (belongsAt 1 0))
      (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun _ => List.mem_cons_self ..)
      (fun j => by
        have e := upMem (bad j)
        rw [Rows.liftIndex] at e
        exact tail e)
  have z : UniformTree env (fun j => inductivePartTree (a j) (b j) (G j)) :=
    isInductiveTree a b (t.add (inductiveSet 0).neg)
      (fun _ => tail (List.mem_cons_self ..)) (fun _ => List.mem_cons_self ..)
  have inc := viaTree v (t.add (inductiveSet 0))
  have body := UniformTree.cut (belongsAt 1 0) y (UniformTree.cut (inductiveSet 0) inc z)
  exact UniformTree.cut (F.bank 0).ex
    (UniformTree.witness (.bank 0) (UniformTree.keep g body))
    (UniformTree.constant env .bankExists)

structure Reader where
  n : Nat
  m : Nat
  k : Nat
  Γ : Ctx
  A : Signed.Formula
  child : Nat
  least : leastInductive (k+1) ∈ indexF.neg :: openedCtx k A Γ
  pos : belongsAt 0 (k+1) ∈ indexF.neg :: openedCtx k A Γ

namespace Reader
def input (j : Reader) := three (state false j.k (.ex j.A) j.Γ) j.child 0
def ctx (j : Reader) := indexF.neg :: openedCtx j.k j.A j.Γ
theorem context : Context input ctx :=
  ⟨cons (deny index) (exposed (.var 0)),fun _ =>
    extend (denyEq (indexEq _)) (exposedEq (tEq _ _ _))⟩
theorem width : Values input Reader.k := ⟨widthAt (.var 0),fun _ => widthEq (tEq _ _ _)⟩

theorem generate : ∃ r, ReadAux r := by
  obtain ⟨r,h⟩ := indexUniform (fun j => j.n+1) Reader.m context width
    (fun _ => List.mem_cons_self ..) context
  refine ⟨r,?_⟩
  intro n m k Γ A least pos j
  erw [indexTreeEq (Nat.succ_pos n) least pos (List.mem_cons_self ..)]
  exact h ⟨n,m,k,Γ,A,j,least,pos⟩
end Reader

end TimeTravelZF.Arithmetic.Certificate.Varying