import TimeTravelZF.BirthLabels

/-! Finite evidence, with all stored subrecords interpreted on their
own birth pages. The instruction interface checks the metadata and
expected slot types. The evidence judgment checks each slot separately. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

inductive Trigger where
  | left | right | collectAt (a : Nat)
  deriving DecidableEq

inductive EntryKind where
  | positive | regularity | minimum
  | trigger (t : Trigger) (C : ZF.Formula)
  deriving DecidableEq

structure Frame where
  kind : EntryKind
  code : Nat
  data : List Nat
  hole : F
  reps : List Nat
  nums : List Nat

def Frame.rep (w : Frame) (i : Nat) := w.reps.getD i 0

def Frame.expected (w : Frame) (s : State) (f : Nat → Nat) :=
  onBoard s.now (f ∘ w.rep) w.nums w.hole

abbrev EntryTest := State → Ledger → Frame → List Body → Bool

inductive Evidence where
  | atom
  | slots (xs : List Nat)
  | pair (a b : Evidence)
  | witness (v : Nat) (a : Evidence)
  | number (n : Nat) (a : Evidence)
  | seal (y t a j : Nat) (payload : Evidence)
  | saved (y t : Nat) (w : Frame) (deps : List (Body × Evidence))

/-- Neither the page coordinates of a seal nor any saved subrecord
is a slot on the live board. -/
def Evidence.send (f : Nat → Nat) : Evidence → Evidence
  | .atom => .atom
  | .slots xs => .slots (xs.map f)
  | .pair a b => .pair (a.send f) (b.send f)
  | .witness v a => .witness (f v) (a.send f)
  | .number n a => .number n (a.send f)
  | .seal y t a j e => .seal (f y) (f t) a j e
  | .saved y t w deps => .saved (f y) (f t) w deps

def pt (s : State) (i : Nat) := Ref.point (point s.now i)

/-- The birth supplying membership on the right, in the three cases
without a suspended subproof. The path test is common to all three. -/
inductive Simple (L : Ledger) (s : State) : Nat → Nat → List Nat → Prop where
  | roof {i j : Nat} : RoofAt s j → Simple L s i j [j]
  | row {i j n k : Nat} {xs : List Nat} : Tagged L s j (.row n) →
      Chain L s k i xs → k < n → Simple L s i j (j :: i :: xs)
  | bank {i j k : Nat} {xs : List Nat} : Tagged L s j .bank →
      Chain L s k i xs → Simple L s i j (j :: i :: xs)

theorem Simple.carry {L M : Ledger} {s u : State} {i j r : Nat} {xs : List Nat}
    {f : Nat → Nat} (e : Simple L s i j xs) (m : Passage s u f r) (ext : Extends L M) :
    Simple M u (f i) (f j) (xs.map f) := by
  cases e with
  | roof a => exact .roof (a.carry m)
  | row a c lt => exact .row (a.carry m ext) (c.carry m ext) lt
  | bank a c => exact .bank (a.carry m ext) (c.carry m ext)

/-- All parameters of the hole, and only those parameters, must have
early representatives. Unused indices can be padded with a seed slot. -/
structure Ready {N : Nat} (b : Batch N) (s : State) (f : Nat → Nat) (w : Frame) : Prop where
  width : w.hole.obj ≤ w.reps.length
  numbers : w.hole.num ≤ w.nums.length
  early : ∀ i, i < w.hole.obj → w.rep i < b.first
  live : ∀ i, i < w.hole.obj → f (w.rep i) < s.now.dots.length

structure Payload {N : Nat} {b : Batch N} {s : State} {f : Nat → Nat}
    {a j v t : Nat} (p : b.Seal s f a j v t) (K : Ledger) (C : ZF.Formula)
    (coords : List Nat) (ρ : Nat → Nat) : Prop where
  tag : Tagged K b.frozen j (.insert C coords)
  width : (F.embed C).obj ≤ coords.length + 1
  atBirth : ∀ i, i+1 < (F.embed C).obj → p.pivot.hist[coords.getD i 0]? = some (ρ i)
  valid : ∀ i, i < (F.embed C).obj → ZF.push a ρ i < b.frozen.now.dots.length

inductive Valid (N : Nat) (check : EntryTest) : Ledger → State → Body → Evidence → Prop where
  | equal {L} {s : State} {i j : Nat} : i < s.now.dots.length → j < s.now.dots.length →
      s.now.same i j = true → Valid N check L s (.eq (pt s i) (pt s j)) .atom
  | path {L} {s : State} {i j : Nat} : i < s.now.dots.length → j < s.now.dots.length →
      s.now.below i j = true → Valid N check L s (.prec (pt s i) (pt s j)) .atom
  | roof {L s i} : RoofAt s i → Valid N check L s (.roof (pt s i)) (.slots [i])
  | row {L s i n xs} : Chain L s n i xs →
      Valid N check L s (.row (.val n) (pt s i)) (.slots (i :: xs))
  | bank {L s x w i} : BankAt L s x w i →
      Valid N check L s (.bank (pt s i)) (.slots [x,w,i])
  | member {L} {s : State} {i j : Nat} {xs} : i < s.now.dots.length → j < s.now.dots.length →
      s.now.below i j = true → Simple L s i j xs →
      Valid N check L s (.mem (pt s i) (pt s j)) (.slots xs)
  | sealedMem {L K s f a j i t C coords ρ e} {b : Batch N} (p : b.Seal s f a j i t) :
      Extends K L → Payload p K C coords ρ →
      Valid N check K b.frozen (onBoard b.frozen.now (ZF.push a ρ) [] (F.embed C)) e →
      Valid N check L s (.mem (pt s i) (pt s t)) (.seal (f b.first) (f (b.first+1)) a j e)
  | numEq {L s n} : Valid N check L s (.numEq (.val n) (.val n)) .atom
  | lt {L s} {n m : Nat} : n < m → Valid N check L s (.lt (.val n) (.val m)) .atom
  | conj {L s A B e d} : Valid N check L s A e → Valid N check L s B d →
      Valid N check L s (.conj A B) (.pair e d)
  | ex {L} {s : State} {v : Nat} {A : Body} {e} : v < s.now.dots.length →
      Valid N check L s (A.openObj 0 (point s.now v)) e →
      Valid N check L s (.ex A) (.witness v e)
  | exN {L s n} {A : Body} {e} : Valid N check L s (A.openNum 0 n) e →
      Valid N check L s (.exN A) (.number n e)
  | ret {L K s f w} {deps : List (Body × Evidence)} {b : Batch N} (p : b.Saved s f) :
      Extends K L → Ready b s f w → sourceGrade w.hole + 1 ≤ p.travel.key.credit →
      check b.frozen K w (deps.map Prod.fst) = true →
      (∀ x ∈ deps, Valid N check K b.frozen x.1 x.2) →
      Valid N check L s (.neg (w.expected s f)) (.saved (f b.first) (f (b.first+1)) w deps)

end TimeTravelZF.Aux.Replay
