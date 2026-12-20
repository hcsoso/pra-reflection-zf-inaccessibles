import TimeTravelZF.CertificateVarying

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

def reflect (n m : Nat) (Γ : Ctx) :=
  (Der.sameRefl (m := m) (Nat.succ_pos n)
    (Γ := (sameAt 0 0).neg :: Γ) (List.mem_cons_self ..)).erase

def supplyRep (i : Num) :=
  Tree.instanceAt ((F.row i 0).conj (sameAt 1 0)) 0
    (.split (.row i 0) (sameAt 0 0) (.clash (.row i 0)) (.clash (sameAt 0 0)))

theorem giveRepEq (hi : 0 < n) (h : F.row i 0 ∈ Γ) (e : sameAt 0 0 ∈ Γ)
    (b : (represents i 0).neg ∈ Γ) :
    (giveRep (m := m) hi h e b).erase = supplyRep i := by
  unfold giveRep supplyRep
  simp only [Der.erase]
  rw [eraseMpr]
  · simp only [Der.erase]
  · simp only [inst,rename,renameSameAt,ZF.push_zero,ZF.push_succ,id_eq]

theorem rowRepEq (h : F.row i 0 ∈ Γ) (b : (represents i 0).neg ∈ Γ) :
    (rowRep (m := m) (Nat.succ_pos n) h b).erase =
      Tree.cut (sameAt 0 0) (supplyRep i) (reflect n m Γ) := by
  unfold rowRep Der.assertSame reflect
  simp only [Der.erase,giveRepEq]

def Reflexive :=
  ∀ {I : Type} {n : Nat} (env : I → Fin n → Nat) (a b : I → Nat) (G : I → Ctx),
    Context env G → UniformTree env (fun j => reflect (a j) (b j) (G j))

structure RowInput where
  n : Nat
  m : Nat
  k : Nat
  Γ : Ctx
  A : Signed.Formula
  child : Nat

namespace RowInput
def env (j : RowInput) := three (state true j.k (.ex j.A) j.Γ) j.child 0
def ctx (j : RowInput) := rowCtx j.A j.Γ
def tree (j : RowInput) := (rowProof j.n j.m j.A j.Γ).erase
theorem context : Context env ctx := by
  have g : Context env (fun j => firstCtx j.A j.Γ) :=
    ⟨firstLevel (.var 0),fun j => firstLevelEq (tEq _ _ _)⟩
  exact (g.object.add (.row (.var 0) 0)).add rep.neg

theorem uniform (h : Reflexive) : UniformTree env tree := by
  have e : tree = fun j : RowInput =>
      Tree.cut (sameAt 0 0) (supplyRep (.var 0)) (reflect j.n (j.m+1) (ctx j)) := by
    funext j
    exact rowRepEq (Γ := ctx j) (i := .var 0)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  rw [e]
  exact UniformTree.cut (sameAt 0 0) (UniformTree.constant env (supplyRep (.var 0)))
    (h env RowInput.n (fun j => j.m+1) ctx context)

theorem generate (h : Reflexive) : ∃ w, RowAux w := by
  obtain ⟨w,e⟩ := uniform h context
  exact ⟨w,fun n m k Γ A j => e ⟨n,m,k,Γ,A,j⟩⟩
end RowInput

end TimeTravelZF.Arithmetic.Certificate.Varying