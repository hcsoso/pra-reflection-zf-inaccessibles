import TimeTravelZF.CertificateVaryingPick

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

variable {T : I → Num}

set_option maxHeartbeats 35000

theorem nextRead (a b : I → Nat) (x : Nat) (t : Numbers env T) (p : Forms env P)
    (g : Context env G) (hi : ∀ j, width (T j) ≤ b j) (hx : ∀ j, x < a j)
    (pos : ∀ j, ((P j).conj (Rows.successor (x+1) 0)).ex ∈ G j)
    (bad : ∀ j, (represents (.succ (T j)) x).neg ∈ G j)
    (prev : ∀ j, Der (a j+1) (b j) ((represents (T j) 0).neg :: P j ::
      Rows.successor (x+1) 0 :: (G j).map F.lift))
    (u : Address env (fun j => (represents (T j) 0).neg :: P j ::
      Rows.successor (x+1) 0 :: (G j).map F.lift) (fun j => (prev j).erase)) :
    UniformTree env (fun j => (readNext (hi j) (hx j) (pos j) (bad j) (prev j)).erase) := by
  have s : Forms env (fun _ => Rows.successor (x+1) 0) := Forms.const _
  have h := p.add (s.add g.object)
  have r := t.representative (Values.const 0)
  have v := toSuccessor (fun j => a j+1) b (x+1) t (r.add h) hi
    (fun _ => Nat.succ_pos _) (fun j => Nat.succ_lt_succ (hx j))
    (fun _ => List.mem_cons_self ..) (fun _ => tail (List.mem_cons_self ..))
    (fun j => List.mem_cons_of_mem _ (tail (shiftDeny (liftRep ..) (bad j))))
  exact Address.openTree g p s (Address.cut h r (v (r.add h)) u)

theorem pickCast {i : Num} (hi : width i ≤ m) (bad : C.ex.neg ∈ Γ)
    (fit : 0 < n+1) (mem : (C.rename (ZF.up Nat.succ)).ex.neg ∈ represents i 0 :: Γ.map F.lift)
    (e : Der (n+1) m (((C.rename (ZF.up Nat.succ)).inst 0).neg :: represents i 0 :: Γ.map F.lift)
       = Der (n+1) m (C.neg :: represents i 0 :: Γ.map F.lift))
    (v : Der (n+1) m (C.neg :: represents i 0 :: Γ.map F.lift)) :
    (chooseRep hi (instanceAt fit mem (e.mpr v))).erase =
      (chooseFor hi bad v).erase := by
  rw [pickEq,forEq]
  simp only [Der.erase]
  rw [eraseMpr e v (by rw [Der.cancel])]
  rfl

def nextBranch {x : Nat} (hi : width i ≤ m) (hx : x < n)
    (pos : represents (.succ i) x ∈ Γ)
    (prev : Der (n+1) m (C.neg :: represents i 0 :: Γ.map F.lift)) :
    Der (n+1) m ((C.conj (Rows.successor (x+1) 0)).neg :: represents i 0 :: Γ.map F.lift) := by
  apply Der.split (List.mem_cons_self ..)
  · refine Der.keep ?_ prev
    intro X p
    exact List.mem_cons.mpr ((List.mem_cons.mp p).imp_right (fun q => List.mem_cons_of_mem _ q))
  have rep := upMem pos
  rw [liftRep] at rep
  exact fromSucc hi (x := 0) (y := x+1) (Nat.succ_pos _) (Nat.succ_lt_succ hx)
    (tail (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (tail rep)) (List.mem_cons_self ..)

theorem nextBranchEq {x : Nat} (hi : width i ≤ m) (hx : x < n)
    (pos : represents (.succ i) x ∈ Γ)
    (bad : (C.conj (Rows.successor (x+1) 0)).ex.neg ∈ Γ)
    (prev : Der (n+1) m (C.neg :: represents i 0 :: Γ.map F.lift)) :
    (giveNext hi hx pos bad prev).erase =
      (chooseFor hi bad (nextBranch hi hx pos prev)).erase := by
  unfold giveNext
  rw [pickCast hi bad]
  rfl

theorem nextGive (a b : I → Nat) (x : Nat) (t : Numbers env T) (p : Forms env P)
    (g : Context env G) (hi : ∀ j, width (T j) ≤ b j) (hx : ∀ j, x < a j)
    (pos : ∀ j, represents (.succ (T j)) x ∈ G j)
    (bad : ∀ j, ((P j).conj (Rows.successor (x+1) 0)).ex.neg ∈ G j)
    (prev : ∀ j, Der (a j+1) (b j) ((P j).neg :: represents (T j) 0 :: (G j).map F.lift))
    (u : Address env (fun j => (P j).neg :: represents (T j) 0 :: (G j).map F.lift)
      (fun j => (prev j).erase)) :
    UniformTree env (fun j => (giveNext (hi j) (hx j) (pos j) (bad j) (prev j)).erase) := by
  have s : Forms env (fun _ => Rows.successor (x+1) 0) := Forms.const _
  have h := (t.representative (Values.const 0)).add g.object
  have branch := (p.and s).neg.add h
  have v := fromSuccessor (fun j => a j+1) b (x+1) t (s.neg.add branch) hi
    (fun _ => Nat.succ_pos _) (fun j => Nat.succ_lt_succ (hx j))
    (fun _ => tail (List.mem_cons_self ..))
    (fun j => List.mem_cons_of_mem _ (tail (by have z := upMem (pos j); rw [liftRep] at z; exact z)))
    (fun _ => List.mem_cons_self ..)
  simp only [nextBranchEq]
  refine chooseTree a b t (p.and s) g hi bad (fun j => nextBranch (hi j) (hx j) (pos j) (prev j)) ?_
  exact (p.split s (Address.keep (p.neg.add h) u) v) branch

end TimeTravelZF.Arithmetic.Certificate.Varying