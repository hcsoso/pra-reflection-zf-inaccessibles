import TimeTravelZF.BoundaryTITransferComparison
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer
open Aux Aux.F Aux.Der Aux.Rows Aux.Replay.Numeric
open Aux.Union (tail)

open Aux.Trace
variable {n m x y z : Nat} {Γ : Ctx} {i j : Num}

def triple (i j : Num) (x y z : Nat) (A : F) :=
  (((outer i A).instN j).rename (ZF.up (ZF.up (ZF.push x id)))).rename
    (ZF.up (ZF.push y id)) |>.inst z

def slot (x y z a : Nat) :=
  ZF.push z id (ZF.up (ZF.push y id) (ZF.up (ZF.up (ZF.push x id)) a))

theorem tripleRep (i j : Num) (x y z a : Nat) (u : Num) :
    triple i j x y z (represents u a) = represents (two i j u) (slot x y z a) := by
  unfold triple outer F.instN F.inst
  rw [substRep,substRep,renameRep,renameRep,renameRep]
  rfl

theorem tripleResult (o : Op) (i j : Num) (x y z : Nat) :
    triple i j x y z (result o) = represents (o.result i j) z := by
  unfold result
  rw [tripleRep]
  have e : two i j (o.result (.var 1) (.var 0)) = o.result i j := by
    cases o
    · exact congrArg (fun a => Signed.Term.add a j) (twoLeft i j)
    · exact congrArg (fun a => Signed.Term.mul a j) (twoLeft i j)
  rw [e]
  rfl

theorem tripleOperation (o : Op) (i j : Num) (x y z : Nat) :
    triple i j x y z (operation o) = o.rel.test x y z := by
  have e (σ : Nat → Num) : (o.rel.test 2 1 0).substN σ = o.rel.test 2 1 0 := by
    unfold Trace.Relation.test
    rw [substEmbed]
  unfold operation triple outer F.instN F.inst
  rw [e,e,Trace.Relation.renameTest,Trace.Relation.renameTest,Trace.Relation.renameTest]
  rfl

def useFour {A B C D : F} (a : A ∈ Γ) (b : B ∈ Γ) (c : C ∈ Γ) (d : D.neg ∈ Γ)
    (h : (A.conj (B.conj (C.conj D.neg))).neg ∈ Γ) : Der n m Γ := by
  refine split h ?_ (split (List.mem_cons_self ..) ?_ ?_)
  · exact clash (List.mem_cons_of_mem _ a) (List.mem_cons_self ..)
  · exact clash (tail b) (List.mem_cons_self ..)
  · exact useTwo (tail c) (tail d) (List.mem_cons_self ..)

def openTrace {C D : F} (hi : width i ≤ m) (hj : width j ≤ m)
    (hx : x < n) (hy : y < n) (hz : z < n)
    (a : represents i x ∈ Γ) (b : represents j y ∈ Γ)
    (h : (traceFailure C D).neg ∈ Γ)
    (c : triple i j x y z C ∈ Γ) (d : (triple i j x y z D).neg ∈ Γ) : Der n m Γ := by
  have l : triple i j x y z (represents (.var 1) 2) ∈ Γ := by
    rw [tripleRep,twoLeft]; exact a
  have r : triple i j x y z (represents (.var 0) 1) ∈ Γ := by
    rw [tripleRep,twoRight]; exact b
  refine instanceN hi h ?_
  simp only [F.instN,F.substN]
  refine instanceN hj (List.mem_cons_self ..) ?_
  simp only [F.instN,F.substN]
  refine instanceAt hx (List.mem_cons_self ..) ?_
  simp only [F.inst,F.rename]
  refine instanceAt hy (List.mem_cons_self ..) ?_
  simp only [F.inst,F.rename]
  refine instanceAt hz (List.mem_cons_self ..) ?_
  simp only [F.inst,F.rename]
  exact useFour (List.mem_cons_of_mem _ (tail (tail l))) (List.mem_cons_of_mem _ (tail (tail r)))
    (List.mem_cons_of_mem _ (tail (tail c))) (List.mem_cons_of_mem _ (tail (tail d)))
    (List.mem_cons_self ..)

def openExtract (o : Op) (run : o.Extract) (hi : width i ≤ m) (hj : width j ≤ m)
    (hx : x < n) (hy : y < n) (hz : z < n)
    (a : represents i x ∈ Γ) (b : represents j y ∈ Γ)
    (c : o.rel.test x y z ∈ Γ) (d : (represents (o.result i j) z).neg ∈ Γ)
    (h : (extract o run).bad.neg ∈ Γ) : Der n m Γ := by
  refine openTrace (C := operation o) (D := result o) hi hj hx hy hz a b h ?_ ?_
  · rw [tripleOperation]; exact c
  · rw [tripleResult]; exact d

def openConstruct (o : Op) (run : o.Construct) (hi : width i ≤ m) (hj : width j ≤ m)
    (hx : x < n) (hy : y < n) (hz : z < n)
    (a : represents i x ∈ Γ) (b : represents j y ∈ Γ)
    (c : represents (o.result i j) z ∈ Γ) (d : (o.rel.test x y z).neg ∈ Γ)
    (h : (construct o run).bad.neg ∈ Γ) : Der n m Γ := by
  refine openTrace (C := result o) (D := operation o) hi hj hx hy hz a b h ?_ ?_
  · rw [tripleResult]; exact c
  · rw [tripleOperation]; exact d

open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel.Agreement

def allThirteen (q : Program 3) (path : Includes cutRule q) :
    Proof (n := 0) [] (.all (.all (.all (spliceLaw q transferBooks (.var 2) (.var 1) (.var 0))))) :=
  spliceInPRA q path transferBooks

end TimeTravelZF.Inaccessible.Induction.Transfer
