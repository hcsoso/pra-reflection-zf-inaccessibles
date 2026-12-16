import TimeTravelZF.PackageCall

/-! One executable dispatcher for the logical fragment. Every successful
transition emits one legal move. A return to a special instruction carries
the restored data for that instruction. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

inductive Control where
  | proof (t : Tree) (Γ : Ctx) (w : Frame) (xs : Slots) (pc : Nat)
  | special (w : Frame) (xs : Slots)

structure Output where
  move : Move
  state : State
  next : Control

def dispatch (P : List Site) (c : Resumption) : Option Output := do
  if c.frame.kind = .positive then
    let site ← P[c.frame.code]?
    return ⟨c.move,c.out,.proof site.child (site.hole :: site.ctx) c.frame c.inputs
      (c.frame.code+1)⟩
  else return ⟨c.move,c.out,.special c.frame c.inputs⟩

def advance (N : Nat) (s : State) (moves : List Move) (t : Tree)
    (Γ : Ctx) (w : Frame) (xs : Slots) (pc : Nat) : Option Output := do
  let m := padMove N moves
  let u ← Game.step N s m
  return ⟨m,u,.proof t Γ w (moveSlots u id xs) pc⟩

def logical (P : List Site) (N : Nat) (s : State) (moves : List Move)
    (t : Tree) (Γ : Ctx) (w : Frame) (xs : Slots) (pc : Nat) : Option Output :=
  match t with
  | .clash A => (clash N s Γ A xs).bind (dispatch P)
  | .keep Δ l => (selectEvidence Γ Δ xs).bind fun ys => advance N s moves l Δ w ys pc
  | .cut A l r => do
    let x := retained N (seed N) moves 0
    let (u,ys) ← choose N s x (branch w pc A) xs
    return ⟨.draw x 2,u,.proof r (A.neg :: Γ) w ys (rightPC pc w A Γ l)⟩
  | .unpack A B l => (unpack Γ A B xs).bind fun ys =>
    advance N s moves l (A :: B :: Γ) w ys pc
  | .split A B _ _ => (pairCall N s Γ A B xs).bind (dispatch P)
  | .witness A l => (takeObject s Γ A xs).bind fun (v,ys) =>
    advance N s moves l (A :: Γ.map F.lift) (w.objCons v) ys pc
  | .witnessN A l => (takeNumber s Γ A xs).bind fun (v,ys) =>
    advance N s moves l (A :: Γ.map F.liftN) (w.numCons v) ys pc
  | .instanceAt A i _ => (objCall N s Γ A i w xs).bind (dispatch P)
  | .instanceN A u _ => (numCall N s Γ A u w xs).bind (dispatch P)
  | _ => none

def Logical : Tree → Prop
  | .clash .. | .keep .. | .cut .. | .unpack .. | .split .. | .doubleNeg ..
  | .witness .. | .witnessN .. | .instanceAt .. | .instanceN .. => True
  | _ => False

structure ProgramOK (P : List Site) (N : Nat) : Prop where
  order : Ordered P
  shapes : ∀ p ∈ P, Normal p.child (p.hole :: p.ctx)
  limit : budgetFor P ≤ N

def Enabled (P : List Site) (test : EntryTest) (N : Nat) (L : Ledger)
    (s : State) (history : List Move) : Control → Prop
  | .proof t Γ w xs pc => Normal t Γ ∧ Active P test N L s t Γ w xs pc
  | .special w xs => w.kind ≠ .positive ∧ ∃ (prior : List Move) (c : Resumption),
      history = prior ++ [c.move] ∧ s = c.out ∧ w = c.frame ∧ xs = c.inputs ∧
      Delivered N (entry P test) L prior c

def Progress (P : List Site) (test : EntryTest) (N : Nat) (L : Ledger)
    (moves : List Move) (out : Option Output) : Prop :=
  ∃ o, out = some o ∧ run N (seed N) (moves ++ [o.move]) = some o.state ∧
    Enabled P test N L o.state (moves ++ [o.move]) o.next

variable {P : List Site} {test : EntryTest} {N pc : Nat} {L : Ledger} {moves : List Move}
  {s u : State} {t : Tree} {Γ : Ctx} {w : Frame} {xs : Slots}

theorem dispatch_progress (p : ProgramOK P N) {c : Resumption}
    (d : Delivered N (entry P test) L moves c) :
    Progress P test N L moves (dispatch P c) := by
  by_cases kind : c.frame.kind = .positive
  · obtain ⟨site,code,play,next⟩ := restoreCut p.order d kind
    refine ⟨⟨c.move,c.out,.proof site.child (site.hole :: site.ctx) c.frame c.inputs
      (c.frame.code+1)⟩,by simp [dispatch,kind,code],play,?_,next⟩
    exact p.shapes _ (List.mem_of_getElem? code)
  · exact ⟨⟨c.move,c.out,.special c.frame c.inputs⟩,by simp [dispatch,kind],
      d.legal,kind,moves,c,rfl,rfl,rfl,rfl,d⟩

theorem advance_progress (ok : run N (seed N) moves = some s)
    (play : run N (seed N) (moves ++ [padMove N moves]) = some u) (shape : Normal t Γ)
    (h : Active P test N L u t Γ w (moveSlots u id xs) pc) :
    Progress P test N L moves (advance N s moves t Γ w xs pc) := by
  have exec : Game.step N s (padMove N moves) = some u := by
    rw [run_append,ok] at play
    change ((Game.step N s (padMove N moves)).bind fun t => some t) = some u at play
    cases e : Game.step N s (padMove N moves) <;> rw [e] at play <;> exact play
  exact ⟨⟨padMove N moves,u,.proof t Γ w (moveSlots u id xs) pc⟩,
    by simp [advance,exec],play,shape,h⟩

theorem logical_progress (p : ProgramOK P N) (ok : run N (seed N) moves = some s)
    (logic : Logical t) (shape : Normal t Γ) (h : Active P test N L s t Γ w xs pc) :
    Progress P test N L moves (logical P N s moves t Γ w xs pc) := by
  cases t <;> try exact False.elim logic
  case doubleNeg => exact False.elim shape
  case cut A l r =>
    obtain ⟨u,ys,exec,play,next⟩ := cutStep ok p.limit h
    rw [Normal] at shape
    exact ⟨⟨.draw (retained N (seed N) moves 0) 2,u,
      .proof r (A.neg :: Γ) w ys (rightPC pc w A Γ l)⟩,by simp [logical,exec],
      play,shape.2,next⟩
  case clash =>
    obtain ⟨c,exec,d⟩ := clashStep ok h
    rw [logical,exec]
    exact dispatch_progress p d
  case split =>
    obtain ⟨c,exec,d⟩ := pairStep ok h shape
    rw [logical,exec]
    exact dispatch_progress p d
  case instanceAt =>
    obtain ⟨c,exec,d⟩ := objStep ok h shape
    rw [logical,exec]
    exact dispatch_progress p d
  case instanceN =>
    obtain ⟨c,exec,d⟩ := numStep ok h shape
    rw [logical,exec]
    exact dispatch_progress p d
  case keep =>
    obtain ⟨ys,u,exec,play,next⟩ := keepStep ok h
    rw [logical,exec]
    exact advance_progress ok play (by rwa [Normal] at shape) next
  case unpack =>
    obtain ⟨ys,u,exec,play,next⟩ := unpackStep ok h
    rw [logical,exec]
    exact advance_progress ok play (by rwa [Normal] at shape) next
  case witness =>
    obtain ⟨v,ys,u,exec,play,next⟩ := witnessStep ok h
    rw [logical,exec]
    exact advance_progress ok play (by rwa [Normal] at shape) next
  case witnessN =>
    obtain ⟨v,ys,u,exec,play,next⟩ := witnessNStep ok h
    rw [logical,exec]
    exact advance_progress ok play (by rwa [Normal] at shape) next

end TimeTravelZF.Aux.Replay
