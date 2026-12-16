import TimeTravelZF.FamilyRules

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Family
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF Clause Matrix

variable {Γ : Seq} {a d : Nat} {X Y : Form}

def Term.castTo (x : Term X) (e : ∀ A, X A = Y A) : Term Y :=
  ⟨x.p,fun A k => by rw [x.ok, e]⟩

def ContextP.castTo {Δ : Seq} (g : ContextP Γ) (e : ∀ A, Γ A = Δ A) : ContextP Δ :=
  ⟨g.p,fun A k => by rw [g.ok, e]⟩

def readAll (x : Term X) (y : Term Y) (i : Nat) (hi : i < d)
    (e : ∀ A, (X A).inst i = Y A) (h : ∀ A, (X A).all ∈ Γ A)
    (l : Plan a d (fun A => Y A :: Γ A)) : Plan a d Γ := by
  intro g
  refine instantiate x.neg y.neg i hi (fun A => congrArg F.neg (e A)) h
    (flip y (fun _ => List.mem_cons_self ..) (keep (pushP y g) ?_ l)) g
  intro A Z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)

def fromMember (j : Nat) (hj : j < d) (raw : ∀ A, F.mem 0 j ∈ Γ A)
    (eq : ∀ A, sameAt 1 0 ∈ Γ A) (bad : ∀ A, (belongsAt 1 j).neg ∈ Γ A) :
    Plan a d Γ := by
  let Δ := [F.mem 0 j,sameAt 1 0,(belongsAt 1 j).neg]
  let t : Der d 0 Δ := Der.fromWitness (u := 0) (i := 1) (j := j) (by omega)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  intro g
  refine ⟨weakenP (Quote.addr t.erase Δ) g.p,?_⟩
  intro k A _
  refine import_ok (Δ := Δ) (g.ok A k) ⟨t.erase, Tree.moreDepth t.checked (by omega)
    (Nat.le_refl _), Internal.Stock.memberSupport (u := 0) (i := 1) (j := j) (d := d)
      (by omega) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), Quote.eval_addr _ _ _⟩ ?_
  intro Z hz
  simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact raw A
  · exact eq A
  · exact bad A

def member (j : Nat) (h : ∀ A, belongsAt 0 j ∈ Γ A)
    (lifted : ContextP (fun A => (Γ A).map F.lift))
    (l : Plan a (d+1) (fun A =>
      F.mem 0 (j+1) :: sameAt 1 0 :: (Γ A).map F.lift)) : Plan a d Γ := by
  let x := atom (.mem 0 (j+1))
  let y := atom (sameAt 1 0)
  refine witness (x.conj y) (fun A => ?_) lifted ?_
  · rw [← Der.belongsBody 0 j]
    exact h A
  refine unpack x y (fun _ => List.mem_cons_self ..) ?_
  refine keep (pushP x (pushP y lifted)) ?_ l
  intro A Z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact List.mem_cons_self ..
  rcases List.mem_cons.mp hz with rfl | hz
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))

def arg (i r : Nat) : Term (fun A => Selection.atArg A i r) :=
  ⟨TriggerKeys.embedCode.apply₁ (Schema.selectMatrix i r (.proj 0)),by
    intro A k
    have hp : (.proj 0 : Program 2).eval (two A.code k) = A.code := rfl
    rw [app₁, Schema.selectMatrix_eq hp, TriggerKeys.eval_embedCode]
    rfl⟩

def lawP (b c r : Nat) : Term (fun A => Selection.law A b c r) :=
  ((atom (.mem 0 (b+1))).iff ((atom (.mem 0 (c+1))).conj (arg 0 (r+1)))).all

def transfer (i j : Nat) (order : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1))
    (eq : ∀ A, sameAt 1 0 ∈ Γ A) (pos : ∀ A, Selection.atArg A i 4 ∈ Γ A)
    (neg : ∀ A, (Selection.atArg A j 4).neg ∈ Γ A) : Plan 1 4 Γ := fun g =>
  ⟨Schema.transfer i j 4 (.proj 0) g.p, fun {k A} sc =>
    Schema.transfer_ok (a := .proj 0) rfl (g.ok A k) sc (by omega) (by omega)
      (Nat.le_refl _) (eq A) order (pos A) (neg A)⟩

def readRaw (h : ∀ A, Selection.law A 2 3 4 ∈ Γ A)
    (l : Plan 1 4 (fun A => (F.mem 0 2).iff ((F.mem 0 3).conj (Selection.atArg A 0 4)) :: Γ A)) :
    Plan 1 4 Γ := by
  refine readAll ((atom (.mem 0 3)).iff ((atom (.mem 0 4)).conj (arg 0 5)))
    ((atom (.mem 0 2)).iff ((atom (.mem 0 3)).conj (arg 0 4))) 0 (by decide) ?_ h l
  intro A
  have e : (Selection.atArg A 0 5).rename (ZF.push 0 id) = Selection.atArg A 0 4 :=
    Selection.move (i := 0) (ZF.push 0 id) (fun _ => rfl)
  simp only [F.inst, F.iff, F.imp, F.rename, e, ZF.push_zero, ZF.push_succ, id_eq]

end TimeTravelZF.Aux.Replay.Numeric.Source.Family
