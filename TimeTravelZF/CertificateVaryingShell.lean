import TimeTravelZF.CertificateVaryingOperands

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

variable {L M : I → Nat}

namespace TermCode
variable {p o : Nat} {q : Num}

open Aux.Trace
variable {op : Op} {i₁ i₂ : Num} {T S : I → Num}

variable {W : I → Tree}

def outCtx (a b : Num) (C : F) (Γ : Ctx) :=
  leftRep a :: rightRep b :: C :: (Γ.map F.lift).map F.lift
def body (o : Nat) (a b : Num) (C : F) :=
  (leftValue o a).conj ((rightValue o b).conj C)
def readShell (o : Nat) (a b : Num) (C : F) (Γ : Ctx) (l r w : Tree) :=
  Tree.witness (body o a b C).ex
    (openTree (leftValue o a) ((rightValue o b).conj C) ((body o a b C).ex :: Γ.map F.lift)
      (.unpack (rightValue o b) C (.keep (readOuter o a b C Γ)
        (.cut (rightRep b) (.cut (leftRep a) (.keep (outCtx a b C Γ) w) l) r))))
def firstChoice (o : Nat) (a b : Num) (C : F) (Γ : Ctx) :=
  (body o a b C).ex.neg :: rightRep a :: Γ.map F.lift
def chooseProof (n m : Nat) (a : Num) (Γ : Ctx) :=
  (rowRep (m := m) (i := subTerm Signed.Term.var a) (Nat.succ_pos n)
    (Γ := (rightRep a).neg :: F.row (subTerm Signed.Term.var a) 0 :: Γ.map F.lift)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)).erase
def giveShell (n m o : Nat) (a b : Num) (C : F) (Γ : Ctx) (l r w : Tree) :=
  let D := body o a b C
  let Δ := firstChoice o a b C Γ
  let branch := Tree.split (leftValue o a) ((rightValue o b).conj C) l
      (.split (rightValue o b) C r (.keep (outCtx a b C.neg Γ) w))
  pickFor (subTerm Signed.Term.var a) D.ex Γ
    (pickFor (subTerm Signed.Term.var b) D Δ branch (chooseProof (n+1) m b Δ))
    (chooseProof n m a Γ)

def leftBranch (C : F) (d : Bool) (h : Inputs n m k o Signed.Term.var Γ)
    (ha : i₁.arity ≤ k) (b : Num) : Der (n+2) m (leftCtx d o i₁ b C Γ) := by
  cases d with
  | false =>
    exact (terms i₁).read (((((h.shift.shift.cons _).cons _).cons _).cons _).cons _) ha
      (z := 1) (by omega) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  | true =>
    exact (terms i₁).give (((((h.shift.shift.cons _).cons _).cons _).cons _).cons _) ha
      (z := 1) (by omega) (tail (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
def rightBranch (C : F) (d : Bool) (h : Inputs n m k o Signed.Term.var Γ)
    (a : Num) (hb : i₂.arity ≤ k) : Der (n+2) m (rightCtx d o a i₂ C Γ) := by
  cases d with
  | false =>
    exact (terms i₂).read ((((h.shift.shift.cons _).cons _).cons _).cons _) hb
      (z := 0) (by omega) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  | true =>
    exact (terms i₂).give ((((((h.shift.shift.cons _).cons _).cons _).cons _).cons _).cons _) hb
      (z := 0) (by omega) (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)

variable (h : Inputs n m k o Signed.Term.var Γ) (ha : i₁.arity ≤ k) (hb : i₂.arity ≤ k)
theorem readTwoEq (pos : twoValues o i₁ i₂ C ∈ Γ)
    (next : Der (n+2) m (outCtx i₁ i₂ C Γ)) :
    (readTwo (terms i₁) (terms i₂) h ha hb pos next).erase =
      readShell o i₁ i₂ C Γ (leftBranch C false h ha i₂).erase
        (rightBranch C false h i₁ hb).erase next.erase := rfl

theorem giveTwoEq (bad : (twoValues o i₁ i₂ C).neg ∈ Γ)
    (next : Der (n+2) m (outCtx i₁ i₂ C.neg Γ)) :
    (giveTwo (terms i₁) (terms i₂) h ha hb bad next).erase =
      giveShell n m o i₁ i₂ C Γ (leftBranch C true h ha i₂).erase
        (rightBranch C true h i₁ hb).erase next.erase := by
  unfold twoValues at bad
  unfold giveTwo
  rw [forEq,forEq]
  rw [eraseMpr]
  · rfl
  · simp only [List.map_cons,liftRep]

end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying