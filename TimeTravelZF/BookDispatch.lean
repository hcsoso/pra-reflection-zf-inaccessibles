import TimeTravelZF.BookValid

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
/-- A total path reader. The fallback is unreachable on listed paths. -/
def advance : Site → Bool → Site
  | ⟨.keep H u,a,b,_⟩, false => ⟨u,a,b,H⟩
  | ⟨.cut A u _,a,b,Γ⟩, false => ⟨u,a,b,A :: Γ⟩
  | ⟨.cut A _ v,a,b,Γ⟩, true => ⟨v,a,b,A.neg :: Γ⟩
  | ⟨.unpack A B u,a,b,Γ⟩, false => ⟨u,a,b,A :: B :: Γ⟩
  | ⟨.witness A u,a,b,Γ⟩, false => ⟨u,a+1,b,A :: Γ.map F.lift⟩
  | ⟨.witnessN A u,a,b,Γ⟩, false => ⟨u,a,b+1,A :: Γ.map F.liftN⟩
  | s,_ => s

theorem Reach.read {s z : Site} {p : List Bool} (h : Reach s p z) :
    p.foldl advance s = z := by
  induction h with
  | here => rfl
  | keep _ ih | left _ ih | right _ ih | unpack _ ih | obj _ ih | num _ ih => exact ih

theorem readValid {j : Nat} {p : List Bool} (h : (j,p) ∈ catalogue) :
    let z := p.foldl advance (startAt j)
    Reach (startAt j) p z ∧ z.Valid := by
  obtain ⟨z,hz,ok⟩ := catalogueValid h
  dsimp only
  rw [hz.read]
  exact ⟨hz,ok⟩

def CheckedCases (Δ : List (Formula n)) (x g : Term n) (R : Formula n) :=
  ∀ (j : Nat) (p : List Bool), j < 13 → ∀ z : Site, Reach (startAt j) p z → z.Valid →
    Proof Δ (.imp (.conj (.eq x (address (j,p))) (.eq (ctx x) g)) R)

def useChecked (k : CheckedCases Δ x g R) : Cases Δ x g R := by
  rintro ⟨j,p⟩ mem
  have h := readValid mem
  exact k j p ((listed j p).mp mem).1 _ h.1 h.2
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
