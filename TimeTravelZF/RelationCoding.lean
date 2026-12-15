import TimeTravelZF.RelationBackward

/-! A syntactic scheme of the auxiliary calculus. At width n the input
matrix can mention all n parameters. The two covers and the relation
are fresh, so opening them must shift those parameters. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Relation
open F Der

variable {n m v c d : Nat} {A : ZF.Formula} {Γ : Ctx}

private def verify (sc : A.Scoped (n+2)) (hc : c < n) (hd : d < n)
    (inner : covers (c+1) (v+1) ∈ Γ) (outer : covers (d+1) (c+1) ∈ Γ)
    (law : lawAt A v d ∈ Γ) (bad : (condition A v).neg ∈ Γ) : Der (n+1) m Γ := by
  unfold condition at bad
  apply denyAll bad
  apply denyAll (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    have old : (lawAt A v d).lift.lift ∈ (Γ.map lift).map lift :=
      List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) law)
    exact forward (v := v) (d := d) sc
      (by simp only [List.mem_cons, List.map_cons, old, or_true])
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    have old {U : F} (h : U ∈ Γ) : U.lift.lift ∈ (Γ.map lift).map lift :=
      List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) h)
    have i : covers (c+3) (v+3) ∈ (Γ.map lift).map lift := old inner
    have o : covers (d+3) (c+3) ∈ (Γ.map lift).map lift := old outer
    exact backward (v := v) (A := A) hc hd
      (by simp only [List.mem_cons, List.map_cons, i, or_true])
      (by simp only [List.mem_cons, List.map_cons, o, or_true])
      (by simp only [List.mem_cons, List.map_cons, old law, or_true])
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

private theorem fitSep {B : ZF.Formula} (sc : B.Scoped (n+1)) (hd : d < n) :
    (separation d B).Fits n m := by
  have hs : ((test d B).rename (ZF.up Nat.succ)).Scoped (n+2) := by
    have ok : (test d B).Scoped (n+1) := by simp [test, sc, hd]
    apply ZF.Formula.scoped_rename ok
    intro k hk
    cases k with
    | zero => exact Nat.succ_pos _
    | succ k => exact Nat.succ_lt_succ hk
  have h := embed_fits hs m
  simp only [separation, exactMembers, all, F.iff, imp, Fits, num, obj, embed_rename] at h ⊢
  omega

def encodeUnder (sc : A.Scoped (n+2)) (hv : v < n) (hc : c < n) (hd : d < n)
    (inner : covers c v ∈ Γ) (outer : covers d c ∈ Γ)
    (bad : (codeExists A v).neg ∈ Γ) : Der n m Γ := by
  have ok := selectedScope sc hv
  refine cut (fitSep ok hd) ?_ (separate hd ok (List.mem_cons_self ..))
  apply witness (A := lawAt A v d) (List.mem_cons_self ..)
  have deny : (ex ((condition A v).rename (ZF.up Nat.succ))).neg ∈ Γ.map lift :=
    List.mem_map_of_mem (f := lift) bad
  apply instanceAt (Nat.succ_pos n) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ deny))
  rw [cancel]
  have i : covers (c+1) (v+1) ∈ Γ.map lift := List.mem_map_of_mem (f := lift) inner
  have o : covers (d+1) (c+1) ∈ Γ.map lift := List.mem_map_of_mem (f := lift) outer
  exact verify (v := v) sc hc hd (by simp [i]) (by simp [o]) (by simp) (List.mem_cons_self ..)

def withCover (hv : v < n)
    (next : Der (n+1) m (covers 0 (v+1) :: Γ.map lift)) : Der n m Γ := by
  have fit : (coverExists v).Fits n m := by
    simp only [coverExists, covers, subset, copyInside, exactMembers, all, F.iff, imp,
      embed, rename, ZF.up_zero, ZF.up_succ, Fits, obj, num]
    omega
  refine cut fit ?_ (getCover hv (List.mem_cons_self ..))
  apply witness (A := covers 0 (v+1)) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

def extra (A : ZF.Formula) := A.rename (ZF.up (ZF.up Nat.succ))

theorem extraScope (sc : A.Scoped (n+2)) : (extra A).Scoped (n+1+2) := by
  apply ZF.Formula.scoped_rename sc
  intro k hk
  match k with
  | 0 => exact Nat.succ_pos _
  | 1 => change 1 < _; omega
  | k+2 => change k+1+2 < _; omega

theorem liftCode (A : ZF.Formula) (v : Nat) :
    (codeExists A v).lift = codeExists (extra A) (v+1) := by
  have e : ZF.up (ZF.up (ZF.up Nat.succ)) ∘ args 0 1 3 =
      args 0 1 3 ∘ ZF.up (ZF.up Nat.succ) := by
    funext k
    match k with | 0 | 1 | _+2 => rfl
  simp only [codeExists, condition, entry, domain, atPair, extra, lift, all, F.iff, imp,
    rename, embed_rename, ZF.Formula.rename_comp, e]
  <;> rfl

/-- No hypotheses on the domain or values of the parameters. -/
def encode (sc : A.Scoped (n+2)) (hv : v < n) (bad : (codeExists A v).neg ∈ Γ) :
    Der n m Γ := by
  apply withCover hv
  apply withCover (Nat.succ_pos n)
  have i : covers 1 (v+2) ∈ (covers 0 (v+1) :: Γ.map lift).map lift :=
    List.mem_map_of_mem (f := lift) (List.mem_cons_self ..)
  have deny : (codeExists A v).lift.lift.neg ∈ (covers 0 (v+1) :: Γ.map lift).map lift :=
    List.mem_map_of_mem (f := lift) (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := lift) bad))
  rw [liftCode, liftCode] at deny
  exact encodeUnder (extraScope (extraScope sc)) (Nat.add_lt_add_right hv 2)
    (c := 1) (d := 0) (by omega) (by omega) (List.mem_cons_of_mem _ i)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ deny)

end TimeTravelZF.Aux.Relation
