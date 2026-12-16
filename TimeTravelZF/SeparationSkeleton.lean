import TimeTravelZF.SchemaSlots

/-! In the raw proof fragment there is no equality rule. Thus each
equality atom may stand for a predicate applied to its first coordinate.
The actual predicate is inserted once and never inspected for holes. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Skeleton
open ZF

def allowed : Tree → Bool
  | .clash _ | .trans .. | .edge .. | .commonRoof .. | .insertFailures .. => true
  | .keep _ l | .unpack _ _ l | .doubleNeg _ l | .witness _ l | .instanceAt _ _ l => allowed l
  | .cut _ l r | .split _ _ l r => allowed l && allowed r
  | _ => false

def dummy := Formula.eq 0 0
def raw : Der 1 0 [(separation 0 dummy).neg] :=
  Der.separate (by decide) (by simp [dummy]) (List.mem_cons_self ..)

set_option maxRecDepth 4096 in
theorem raw_allowed : allowed raw.erase = true := by rfl

def plug (B : Formula) : Nat → Formula → Formula
  | d, .eq i _ => B.rename (Selection.slots i d)
  | _, .mem i j => .mem i j
  | d, .neg A => .neg (plug B d A)
  | d, .conj A C => .conj (plug B d A) (plug B d C)
  | d, .ex A => .ex (plug B (d+1) A)

def fill (B : Formula) : Nat → F → F
  | d, .eq i _ => F.embed (B.rename (Selection.slots i d))
  | d, .neg A => .neg (fill B d A)
  | d, .conj A C => .conj (fill B d A) (fill B d C)
  | d, .ex A => .ex (fill B (d+1) A)
  | d, .exN A => .exN (fill B d A)
  | _, A => A

theorem embed (B A : Formula) (d : Nat) :
    fill B d (F.embed A) = F.embed (plug B d A) := by
  induction A generalizing d <;> simp only [F.embed, fill, plug, *]

theorem rename (B : Formula) (A : F) {d e : Nat} (σ : Nat → Nat)
    (h : ∀ a, σ (a+d) = a+e) :
    fill B e (A.rename σ) = (fill B d A).rename σ := by
  induction A generalizing d e σ with
  | eq i j =>
    have comp : σ ∘ Selection.slots i d = Selection.slots (σ i) e := by
      funext t
      cases t with
      | zero => rfl
      | succ a => exact h a
    simp only [F.rename, fill, F.embed_rename, Formula.rename_comp, comp]
  | ex A ih =>
    have step : ∀ a, up σ (a+(d+1)) = a+(e+1) := by
      intro a
      rw [← Nat.add_assoc, up_succ, h, Nat.add_assoc]
    simp only [F.rename, fill, ih _ step]
  | neg A ih | exN A ih => simp only [F.rename, fill, ih _ h]
  | conj A C ih jh => simp only [F.rename, fill, ih _ h, jh _ h]
  | _ => rfl

theorem inst (B : Formula) (A : F) (d i : Nat) :
    fill B d (A.inst i) = (fill B (d+1) A).inst i :=
  rename B A (push i id) (fun _ => rfl)

theorem lift (B : Formula) (Γ : Ctx) (d : Nat) :
    (Γ.map F.lift).map (fill B (d+1)) = (Γ.map (fill B d)).map F.lift := by
  rw [List.map_map, List.map_map]
  exact congrArg (fun f => Γ.map f) (funext fun A => rename B A Nat.succ (fun _ => rfl))

theorem insert (B C : Formula) (d i b : Nat) :
    fill B d (insertAt i b C) = insertAt i b (plug B (d+1) C) := by
  have h := rename B (F.embed C) (d := d+1) (e := d+2) (up Nat.succ) (fun _ => rfl)
  rw [embed] at h
  simp only [insertAt, failures, fill, h]

theorem root (B : Formula) : fill B 0 (separation 0 dummy) = separation 0 B := by
  have e : Selection.slots 0 2 = up Nat.succ := by funext i; cases i <;> rfl
  simp only [separation, exactMembers, test, dummy, F.all, F.iff, F.imp, F.embed,
    F.rename, fill, e, F.embed_rename, up_zero]

end TimeTravelZF.Aux.Replay.Numeric.Source.Skeleton
