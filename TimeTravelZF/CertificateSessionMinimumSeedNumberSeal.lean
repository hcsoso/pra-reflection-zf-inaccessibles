import TimeTravelZF.CertificateSessionMinimumSeedNumberLeaves
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.NumberBind
open PRLogic PRA
variable {n m d k : Nat} {Δ : List (Formula n)}
set_option maxHeartbeats 700000

open Parameter
variable {S : Slot 2}

def read {d m : Nat} {A : Formula (m+(d+1))} {σ : Fin m → Term n} (x : Term n)
    (h : Procedure S Δ (close (d+1) A σ)) :
    Procedure S Δ (close (m := m+1) d (cast (congrArg Formula (Nat.add_right_comm m d 1)) A) (Fin.cases x σ)) := by
  rw [close] at h
  have a := Procedure.allElim x h
  have b : (fun i => (Specialize.lift σ i).subst (Fin.cases x Term.var)) = Fin.cases x σ := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change ((σ i).rename Fin.succ).subst (Fin.cases x Term.var) = σ i
      rw [Term.subst_rename]
      exact Term.subst_var _
  rw [Formula.instantiate,natural,b] at a
  exact a


def allTwelve (A : Formula 12) := close (n := n) (m := 0) 12 A Fin.elim0

theorem weak (A : Formula 12) : (allTwelve (n := n) A).weaken = allTwelve A := by
  rw [Formula.weaken,← Formula.subst_var ((allTwelve A).rename Fin.succ),Formula.subst_rename,allTwelve,natural]
  exact congrArg (close 12 A) (funext (fun i => Fin.elim0 i))

def expose {A : Formula 12} (σ : Fin 12 → Term n) (p : Procedure S Δ (allTwelve A)) :
    Procedure S Δ (A.subst σ) := by
  have p11 := read (d := 11) (σ 11) p
  have p10 := read (d := 10) (σ 10) p11
  have p9 := read (d := 9) (σ 9) p10
  have p8 := read (d := 8) (σ 8) p9
  have p7 := read (d := 7) (σ 7) p8
  have p6 := read (d := 6) (σ 6) p7
  have p5 := read (d := 5) (σ 5) p6
  have p4 := read (d := 4) (σ 4) p5
  have p3 := read (d := 3) (σ 3) p4
  have p2 := read (d := 2) (σ 2) p3
  have p1 := read (d := 1) (σ 1) p2
  have p0 := read (d := 0) (σ 0) p1
  let τ : Fin 12 → Term n := Fin.cases (σ 0) (Fin.cases (σ 1) (Fin.cases (σ 2) (Fin.cases (σ 3) (Fin.cases (σ 4) (Fin.cases (σ 5) (Fin.cases (σ 6) (Fin.cases (σ 7) (Fin.cases (σ 8) (Fin.cases (σ 9) (Fin.cases (σ 10) (Fin.cases (σ 11) (Fin.elim0))))))))))))
  change Procedure S Δ (A.subst τ) at p0
  have e : τ = σ := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    exact Fin.elim0 i
  rw [e] at p0
  exact p0

def up12 (Δ : List (Formula n)) :=
  (((((((((((Δ.map Formula.weaken).map Formula.weaken).map Formula.weaken).map Formula.weaken).map Formula.weaken).map Formula.weaken).map Formula.weaken).map Formula.weaken).map Formula.weaken).map Formula.weaken).map Formula.weaken).map Formula.weaken

def newArgs (n : Nat) : Fin 12 → Term (n+12) :=
  Specialize.lift (Specialize.lift (Specialize.lift (Specialize.lift (Specialize.lift (Specialize.lift (Specialize.lift (Specialize.lift (Specialize.lift (Specialize.lift (Specialize.lift (Specialize.lift ((Fin.elim0 : Fin 0 → Term n)))))))))))))

def cover {A : Formula 12} (h : Procedure S (up12 Δ) (A.subst (newArgs n))) :
    Procedure S Δ (allTwelve A) :=
  .allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (h))))))))))))

theorem single (A : Formula 12) : up12 [allTwelve (n := n) A] = [allTwelve A] := by
  simp only [up12,List.map_cons,List.map_nil,weak]

theorem two (A B : Formula 12) : up12 [allTwelve (n := n) A,allTwelve B] = [allTwelve A,allTwelve B] := by
  simp only [up12,List.map_cons,List.map_nil,weak]

end TimeTravelZF.Arithmetic.Certificate.NumberBind
