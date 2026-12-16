import TimeTravelZF.ImageFilter

/-! Removing the extra membership test is the only use of the collecting
property. In the difficult branch we have an output and the denial
that it belongs to the collection set. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Family
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF TimeTravelZF.Aux.Relation

def trim {Γ : Seq} {a d : Nat} {L M C : Form} (l : Term L) (m : Term M) (c : Term C)
    (h : ∀ A, (L A).iff ((M A).conj (C A)) ∈ Γ A)
    (bad : ∀ A, ((L A).iff (C A)).neg ∈ Γ A)
    (next : Plan a d (fun A => C A :: (M A).neg :: Γ A)) : Plan a d Γ := by
  intro g
  refine unpack (l.imp (m.conj c)) ((m.conj c).imp l) h
    (Family.split (l.imp c) (c.imp l) ?_ ?_ ?_) g
  · exact fun A => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (bad A))
  · refine flip (l.conj c.neg) (fun _ => List.mem_cons_self ..) ?_
    refine unpack l c.neg (fun _ => List.mem_cons_self ..) ?_
    refine Family.split l (m.conj c).neg (by intro A; simp [F.imp]) ?_ ?_
    · exact clash l (by intro A; simp) (fun _ => List.mem_cons_self ..)
    refine flip (m.conj c) (fun _ => List.mem_cons_self ..) ?_
    refine unpack m c (fun _ => List.mem_cons_self ..) ?_
    exact clash c (by intro A; simp) (by intro A; simp)
  · refine flip (c.conj l.neg) (fun _ => List.mem_cons_self ..) ?_
    refine unpack c l.neg (fun _ => List.mem_cons_self ..) ?_
    refine Family.split (m.conj c) l.neg (by intro A; simp [F.imp]) ?_ ?_
    · refine Family.split m c (fun _ => List.mem_cons_self ..) ?_ ?_
      · refine keep (pushP c (pushP m.neg g)) ?_ next
        intro A Z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · simp
        rcases List.mem_cons.mp hz with rfl | hz
        · simp
        simp [hz]
      exact clash c (by intro A; simp) (fun _ => List.mem_cons_self ..)
    exact clash l.neg (by intro A; simp) (fun _ => List.mem_cons_self ..)

def filterTest (A : Formula) :=
  (belongsAt 0 1).iff ((belongsAt 0 2).conj (Image.output (D A) 0 3 4))
def imageTest (A : Formula) := (belongsAt 0 1).iff (Image.output (D A) 0 3 4)
def filterTestP : Term filterTest :=
  lhs.iff ((atom (belongsAt 0 2)).conj (outputP 0 3 4))
def imageTestP : Term imageTest := lhs.iff (outputP 0 3 4)

def issue (A : Formula) : Ctx :=
  [(imageTest A).neg.ex,(filterTest A).all,
   Collection.bound (Image.skip (D A)) 1 2 2,Image.functional (D A) 2 3]

def issueCode : ContextP issue :=
  pushP imageTestP.neg.ex (pushP filterTestP.all
    (pushP (boundP 1 2 2) (pushP (functionalP 2 3) nil)))

def shiftTest : Term (fun A => (filterTest A).rename (up Nat.succ)) := by
  refine ((atom (belongsAt 0 2)).iff
    ((atom (belongsAt 0 3)).conj (outputP 0 4 5))).castTo ?_
  intro A
  have e : up (up Nat.succ) ∘ args 0 1 5 = args 0 1 6 := by
    funext i
    match i with | 0 | 1 | _+2 => rfl
  simp only [filterTest, F.iff, F.imp, F.rename, Agreement.renameBelongs, Image.output,
    atPair, F.embed_rename, Formula.rename_comp, e]
  rfl

def shiftIssue : ContextP (fun A => (issue A).map F.lift) := by
  refine (pushP ((atom (belongsAt 0 2)).iff (outputP 0 4 5)).neg.ex
    (pushP shiftTest.all (pushP (boundP 2 3 3) (pushP (functionalP 3 4) nil)))).castTo ?_
  intro A
  have e : up (up Nat.succ) ∘ args 0 1 5 = args 0 1 6 := by
    funext i
    match i with | 0 | 1 | _+2 => rfl
  simp only [issue, List.map_cons, List.map_nil, Collection.liftBound, Image.liftFunctional]
  simp only [imageTest, F.lift, F.iff, F.imp, F.rename, Agreement.renameBelongs, Image.output,
    atPair, F.embed_rename, Formula.rename_comp, e]
  rfl

def fourthCtx (A : Formula) : Ctx :=
  [Image.output (D A) 0 3 4,(belongsAt 0 2).neg,
    Collection.bound (Image.skip (D A)) 2 3 3,Image.functional (D A) 3 4]

def fourthCode : ContextP fourthCtx :=
  pushP (outputP 0 3 4) (pushP (atom (belongsAt 0 2)).neg
    (pushP (boundP 2 3 3) (pushP (functionalP 3 4) nil)))

def compareStep (next : Plan 2 4 fourthCtx) : Plan 2 3 thirdCtx := by
  refine flip imageTestP.neg.ex (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
  refine keep issueCode ?_ ?_
  · intro A Z h
    simp only [issue, thirdCtx, Image.filterBody, filterTest, D, List.mem_cons,
      List.not_mem_nil, or_false] at h ⊢
    rcases h with rfl | rfl | rfl | rfl <;> simp
  refine witness imageTestP.neg (fun _ => List.mem_cons_self ..) shiftIssue ?_
  refine readAll shiftTest filterTestP 0 (by decide) (fun A => Der.cancel _) ?_ ?_
  · intro A
    change (filterTest A).all.lift ∈ _
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := F.lift)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  refine trim lhs (atom (belongsAt 0 2)) (outputP 0 3 4) (fun _ => List.mem_cons_self ..)
    (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
  refine keep fourthCode ?_ next
  intro A Z h
  simp only [fourthCtx, issue, List.map_cons, List.map_nil, Collection.liftBound,
    Image.liftFunctional, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp

end TimeTravelZF.Aux.Replay.Numeric.Source.Family
