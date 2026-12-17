import TimeTravelZF.InaccessiblePaste
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}
namespace Trip
variable {ρ : Fin 3 → Nat} {q r : Program 3} {n N i j x z : Nat} {b : Board}

def demand (q r : Program 3) := ifZero.apply₃ q (constNat 3 0) r
def get (q : Program 3) := pred.apply₁ q
def ensure (q r : Program 3) := ifOne q r (constNat 3 0)

theorem requireOK {α : Type} {o : Option α} {f : α → Option State} (enc : α → Nat)
    (h : q.eval ρ = optionNatCode (o.map enc))
    (rest : ∀ y, (get q).eval ρ = enc y → r.eval ρ = saved (f y)) :
    (demand q r).eval ρ = saved (o >>= f) := by
  rw [demand,app₃,eval_ifZero,eval_constNat,h]
  cases o with
  | none => rfl
  | some y =>
    have hv : (get q).eval ρ = enc y := by
      rw [get,app₁,eval_pred,h]
      exact Nat.add_sub_cancel _ _
    rw [show optionNatCode ((some y).map enc) = enc y + 1 from rfl,
      ite_eq_right (Nat.succ_ne_zero _)]
    exact rest y hv

theorem ensureOK {P : Prop} [Decidable P] {f : Unit → Option State}
    (h : q.eval ρ = 1 ↔ P) (rest : r.eval ρ = saved (f ())) :
    (ensure q r).eval ρ = saved ((guard P : Option Unit) >>= f) := by
  rw [ensure,eval_ifOne,eval_constNat]
  by_cases hp : P
  · rw [ite_eq_left (h.mpr hp)]
    simpa [guard,hp] using rest
  · rw [ite_eq_right (mt h.mp hp)]
    simp [guard,hp] <;> rfl

theorem firstOK (h : q.eval ρ = pair i j) : (fstP q).eval ρ = i := by
  rw [fstP,app₁,h,eval_leftCode,unpair_pair]

theorem secondPartOK (h : q.eval ρ = pair i j) : (sndP q).eval ρ = j := by
  rw [sndP,app₁,h,eval_rightCode,unpair_pair]

theorem atOK {α : Type} {enc : α → Nat} {xs : List α}
    (h : q.eval ρ = listCode enc xs) (hi : r.eval ρ = i) :
    (Lists.lookup.apply₂ q r).eval ρ = optionNatCode (xs[i]?.map enc) := by
  rw [app₂,h,hi,Lists.eval_lookup]

theorem slotOK (n : Nat) (h : q.eval ρ = b.code) (hi : r.eval ρ = i) :
    ((ordinary n).apply₂ q r).eval ρ = optionNatCode ((b.ordinary n i).map Dot.code) := by
  rw [app₂,h,hi,ordinaryOK]

def marked (b x z : Program 3) :=
  Lists.member.apply₂ (readMarks.apply₁ b) (pairCode.apply₂ x z)

theorem markedOK {u : Program 3} (hb : q.eval ρ = b.code)
    (hx : r.eval ρ = x) (hz : u.eval ρ = z) :
    (marked q r u).eval ρ = 1 ↔ (x,z) ∈ b.marks := by
  rw [marked,app₂,app₂,app₁,hb,hx,hz,eval_pairCode,marksOK,Diagram.member_iff,
    List.contains_iff_mem]

def conditions (budget board addr key pivot image : Program 3) :=
  let pos := ltP (constNat 3 0) (credit.apply₁ key)
  let full := equalP (credit.apply₁ pivot) budget
  let eq := Lists.member.apply₂ (same.apply₁ board) (pairCode.apply₂ image addr)
  let born := equalP (tick.apply₁ pivot) (tick.apply₁ key)
  andP pos (andP full (andP eq born))

theorem conditionsOK {budget board addr key pivot image : Program 3} {k v : Dot}
    (hn : budget.eval ρ = N) (hb : board.eval ρ = b.code) (hx : addr.eval ρ = x)
    (hk : key.eval ρ = k.code) (hv : pivot.eval ρ = v.code) (hi : image.eval ρ = i) :
    (conditions budget board addr key pivot image).eval ρ = 1 ↔
      0 < k.credit ∧ v.credit = N ∧ b.same i x = true ∧ v.tick = k.tick := by
  simp only [conditions,eval_andP,ltOK,eval_equalP,app₁,app₂,hn,hb,hx,hk,hv,hi,
    eval_constNat,creditOK,tickOK,sameOK,eval_pairCode,Diagram.member_iff,Board.same]

end Trip

end Machine
end TimeTravelZF.Inaccessible
