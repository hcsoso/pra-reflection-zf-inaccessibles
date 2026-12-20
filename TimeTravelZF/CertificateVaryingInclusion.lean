import TimeTravelZF.CertificateVaryingForms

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

def allTree (C D : F) (i : Nat) (Γ : Ctx) (t : Tree) :=
  Tree.instanceAt C.neg i (.doubleNeg D (.keep (D :: Γ) t))
def impTree (C D : F) (Γ : Ctx) (t : Tree) :=
  Tree.split C D.neg (.clash C) (.doubleNeg D (.keep (D :: Γ) t))

theorem allTreeEq {i' : Nat} (h : i' < n) (a : C.all ∈ Γ)
    (p : Der n m (C.inst i' :: Γ)) :
    (useAll h a p).erase = allTree C (C.inst i') i' Γ p.erase := rfl
theorem impTreeEq (a : C.imp D ∈ Γ) (b : C ∈ Γ) (p : Der n m (D :: Γ)) :
    (useImp a b p).erase = impTree C D Γ p.erase := rfl

def premise (w : Nat) := (belongsAt 0 (w+1)).imp (belongsAt 0 1)
def conditionAt (w : Nat) := (inductiveSet 0).imp (premise w).all
def goalAt (w : Nat) := (belongsAt 1 w).imp (belongsAt 1 0)
def unpacked (w : Nat) (Γ : Ctx) := inductiveSet w :: (conditionAt (w+1)).all :: Γ
def via (w : Nat) (Γ : Ctx) :=
  Tree.unpack (inductiveSet w) (conditionAt (w+1)).all
    (allTree (conditionAt (w+1)) (conditionAt w) 0 (unpacked w Γ)
      (impTree (inductiveSet 0) (premise w).all (conditionAt w :: unpacked w Γ)
        (allTree (premise w) (goalAt w) 1
          ((premise w).all :: conditionAt w :: unpacked w Γ)
          (impTree (belongsAt 1 w) (belongsAt 1 0)
            (goalAt w :: (premise w).all :: conditionAt w :: unpacked w Γ)
            (.clash (belongsAt 1 0))))))

theorem firstInst (w : Nat) : (conditionAt (w+1)).inst 0 = conditionAt w := by
  simp only [conditionAt,premise,inst,imp,all,rename,renameInductive,renameBelongs]
  rfl
theorem lastInst (w : Nat) : (premise w).inst 1 = goalAt w := by
  simp only [premise,goalAt,inst,imp,rename,renameBelongs]
  rfl

theorem allCast {i : Nat} (e : C.inst i = D) (hi : i < n) (a : C.all ∈ Γ)
    (castEq : Der n m (C.inst i :: Γ) = Der n m (D :: Γ))
    (p : Der n m (D :: Γ)) :
    (Der.useAll hi a (castEq.mpr p)).erase = allTree C D i Γ p.erase := by
  subst D
  exact allTreeEq hi a p

set_option maxHeartbeats 25000 in
theorem viaEq {w : Nat} (hx : 1 < n) (hb : 0 < n) (least : leastInductive w ∈ Γ)
    (ind : inductiveSet 0 ∈ Γ) (pos : belongsAt 1 w ∈ Γ) (bad : (belongsAt 1 0).neg ∈ Γ) :
    (includedIn (m := m) hx hb least ind pos bad).erase = via w Γ := by
  unfold includedIn
  have e : ((inductiveSet 0).imp (F.all ((belongsAt 0 (w+2)).imp (belongsAt 0 1)))).inst 0 =
      (inductiveSet 0).imp (F.all ((belongsAt 0 (w+1)).imp (belongsAt 0 (0+1)))) := firstInst w
  have f : ((belongsAt 0 (w+1)).imp (belongsAt 0 (0+1))).inst 1 =
      (belongsAt 1 w).imp (belongsAt 1 0) := lastInst w
  simp only [Der.erase,allCast e,allCast f,impTreeEq]
  simp only [via,conditionAt,premise,goalAt,unpacked,Nat.reduceAdd]
  <;> rfl

theorem Forms.useAll (p : Forms env P) (q : Forms env Q) (i : Nat)
    (e : ∀ j, (P j).inst i = Q j) (g : Context env G) (u : UniformTree env U) :
    UniformTree env (fun j => allTree (P j) (Q j) i (G j) (U j)) := by
  have ne : (fun j => (P j).neg.inst i) = fun j => (Q j).neg :=
    funext fun j => congrArg F.neg (e j)
  exact p.neg.instanceAt i (ne.symm ▸ q.neg) (q.doubleNeg (UniformTree.keep (q.add g) u))

theorem Forms.useImp (p : Forms env P) (q : Forms env Q) (g : Context env G)
    (u : UniformTree env U) :
    UniformTree env (fun j => impTree (P j) (Q j) (G j) (U j)) :=
  p.split q.neg p.clash (q.doubleNeg (UniformTree.keep (q.add g) u))

theorem viaTree (h : Values env K) (g : Context env G) :
    UniformTree env (fun j => via (K j+2) (G j)) := by
  have i := h.next.inductiveSet
  have z : Forms env (fun _ => inductiveSet 0) := Forms.const _
  have a : Forms env (fun j => premise (K j+2)) :=
    h.next.next.member.imp (Forms.const _)
  have b : Forms env (fun j => conditionAt (K j+2+1)) :=
    z.imp (h.next.next.next.member.imp (Forms.const _)).all
  have c : Forms env (fun j => conditionAt (K j+2)) := z.imp a.all
  have d : Forms env (fun j => goalAt (K j+2)) := h.memberOne.imp (Forms.const _)
  have r := i.add (b.all.add g)
  have s := c.add r
  have t := a.all.add s
  exact i.unpack b.all (b.useAll c 0 (fun _ => firstInst _) r
    (z.useImp a.all s (a.useAll d 1 (fun _ => lastInst _) t
      (h.memberOne.useImp (Forms.const (belongsAt 1 0)) (d.add t)
        (UniformTree.constant env (.clash (belongsAt 1 0)))))))

end TimeTravelZF.Arithmetic.Certificate.Varying