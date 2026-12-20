import TimeTravelZF.CertificateMPValue

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Scan.MP
open PRLogic Program Stopping Coding
variable {L : HistoryInduction.Language} {other : Program 2}

theorem formulaArrow {n : Nat} (A D : Formula n) (b : Nat)
    (h : formula D = node 3 (node (formula A) b)) :
    ∃ B, D = .imp A B ∧ b = formula B := by
  cases D <;> simp only [formula] at h <;> try (have := (splitNode h).1; contradiction)
  obtain ⟨u,v⟩ := splitNode (splitNode h).2
  exact ⟨_,by rw [formulaUnique _ _ u],v.symm⟩

theorem identifyMajor {n : Nat} {Γ : List (Formula n)} {A : Formula n} {p b : Nat}
    (safe : CorrectAt L (core other) p)
    (e : value (core other) p = premise n (context Γ) (formula A) b) :
    ∃ (B : Formula n) (d : HistoryInduction.Proof L Γ (.imp A B)),
      p = deduction d ∧ b = formula B := by
  rcases safe with reject | ⟨m,Δ,D,d,hp,r⟩
  · exact False.elim (node_ne_nil _ _ (e.symm.trans reject))
  obtain ⟨rfl,t⟩ := splitNode (e.symm.trans r)
  obtain ⟨g,u⟩ := splitNode t
  have eq := contextUnique _ _ g
  subst Δ
  obtain ⟨B,rfl,h⟩ := formulaArrow A D b u.symm
  exact ⟨B,d,hp,h⟩

theorem positiveProof {n : Nat} {Γ : List (Formula n)} {A : Formula n}
    (d : HistoryInduction.Proof L Γ A) : deduction d ≠ 0 := by
  cases d <;> simp only [deduction] <;> try exact node_ne_nil _ _
  cases Γ <;> exact node_ne_nil _ _

theorem mpSound (x : Nat)
    (l : CorrectAt L (core other) (fstN (sndN x)))
    (r : CorrectAt L (core other) (sndN (sndN x))) :
    CorrectAt L (core other) (node 3 x) := by
  unfold CorrectAt
  rw [executeValue]
  rcases r with fail | ⟨n,Γ,A,d,hp,ok⟩
  · exact .inl (by rw [fail,combineReject])
  rw [ok]
  change combine.eval (three (fstN x) (value (core other) (fstN (sndN x)))
    (conclusion n (context Γ) (formula A))) = 0 ∨ _
  rw [combineValue]
  split
  next cut =>
    split
    next test =>
      rw [cut] at test
      obtain ⟨B,f,left,bodyEq⟩ := identifyMajor (Γ := Γ) (A := A) l test
      have pairLive : sndN x ≠ 0 := by
        intro zero
        rw [zero,sndZero] at hp
        exact positiveProof d hp.symm
      have live : x ≠ 0 := by
        intro zero
        exact pairLive (by rw [zero,sndZero])
      have rebuild : x = node (formula A) (node (deduction f) (deduction d)) := by
        exact (fields x live).trans (congrArg₂Node cut ((fields _ pairLive).trans
          (congrArg₂Node left hp)))
      refine .inr ⟨n,Γ,B,.mp f d,congrArg (node 3) rebuild,?_⟩
      rw [bodyEq] at test
      rw [cut,test]
      exact hit _ _ _ _
    next => exact .inl rfl
  next => exact .inl rfl
where
  congrArg₂Node {a b x y : Nat} (h : a = b) (e : x = y) : node a x = node b y := by
    rw [h,e]

theorem mpComplete {n : Nat} {Γ : List (Formula n)} {A B : Formula n} {p q : Nat}
    (l : value (core other) p = sequent Γ (.imp A B))
    (r : value (core other) q = sequent Γ A) :
    value (core other) (node 3 (node (formula A) (node p q))) = sequent Γ B := by
  rw [executeValue]
  simp only [fstNode,sndNode,l,r]
  exact hit _ _ _ _

end TimeTravelZF.Arithmetic.Certificate.Scan.MP