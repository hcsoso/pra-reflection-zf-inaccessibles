import TimeTravelZF.RowCall
import TimeTravelZF.Prefixes

/-! One-step driver for all logical, graph and numerical instructions.
The remaining instructions can consume several moves per invocation. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game Arithmetic Arithmetic.Stopping Coding

inductive Route where
  | logic | graph | numeric | row | other

def route : Tree → Route
  | .clash .. | .keep .. | .cut .. | .unpack .. | .split .. | .doubleNeg ..
  | .witness .. | .witnessN .. | .instanceAt .. | .instanceN .. => .logic
  | .trans .. | .edge .. | .cover .. | .refl .. | .eqMember .. | .eqContainer ..
  | .eqCoord .. => .graph
  | .calculate .. | .nonzero .. | .rowEq .. | .predCases .. | .makeGap .. | .readGap .. =>
    .numeric
  | .bankMember .. | .rowDown .. | .rowUp .. => .row
  | _ => .other

def direct (P : List Site) (N : Nat) (s : State) (moves : List Move)
    (t : Tree) (Γ : Ctx) (w : Frame) (xs : Slots) (pc : Nat) : Option Output :=
  match route t with
  | .logic => logical P N s moves t Γ w xs pc
  | .graph => (graphCall N s Γ xs t).bind (dispatch P)
  | .numeric => (numericCall N s Γ xs w t).bind (dispatch P)
  | .row => (rowCall N s Γ xs w t).bind (dispatch P)
  | .other => none

variable {P : List Site} {test : EntryTest} {N pc : Nat} {L : Ledger} {moves : List Move}
  {s u : State} {t : Tree} {Γ : Ctx} {w : Frame} {xs : Slots}

theorem direct_progress (p : ProgramOK P N) (ok : run N (seed N) moves = some s)
    (handled : route t ≠ .other) (shape : Normal t Γ)
    (h : Active P test N L s t Γ w xs pc) :
    Progress P test N L moves (direct P N s moves t Γ w xs pc) := by
  unfold direct
  cases e : route t with
  | logic =>
    exact logical_progress p ok (by cases t <;> simp [route] at e <;> trivial) shape h
  | graph =>
    have leaf : GraphLeaf t := by cases t <;> simp [route] at e <;> trivial
    obtain ⟨c,exec,d⟩ := graph_correct ok h leaf
    simp only [exec,Option.bind]
    exact dispatch_progress p d
  | numeric =>
    have leaf : ArithmeticLeaf t := by cases t <;> simp [route] at e <;> trivial
    obtain ⟨c,exec,d⟩ := numeric_correct ok h leaf
    simp only [exec,Option.bind]
    exact dispatch_progress p d
  | row =>
    have leaf : RowLeaf t := by cases t <;> simp [route] at e <;> trivial
    obtain ⟨c,exec,d⟩ := row_correct ok h leaf
    simp only [exec,Option.bind]
    exact dispatch_progress p d
  | other => exact (handled e).elim

structure Config where
  history : List Move
  board : State
  labels : Ledger
  control : Control

structure StateOK (P : List Site) (test : EntryTest) (N : Nat) (z : Config) : Prop where
  play : run N (seed N) z.history = some z.board
  ticks : z.labels.length ≤ z.board.archive.length
  ready : Enabled P test N z.labels z.board z.history z.control

def initialConfig (N : Nat) (d : Tree) : Config :=
  ⟨[],seed N,[none,none],.proof d [] emptyFrame [] 0⟩

def compiled (p : Nat) := (compileTree p).map (fun d => lower d [])

theorem compiled_start (p : Nat) (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) :
    ∃ d, compiled p = some d ∧ ∀ N, cutBudget d ≤ N →
      0 < N ∧ ProgramOK (cutTable d) N ∧
      ∀ test, StateOK (cutTable d) test N (initialConfig N d) := by
  obtain ⟨t,read,check⟩ := (compileTree_exact p).mp ok
  let d := lower t []
  have checked : d.check 0 0 [] = true := lower_checked check (by simp [Scoped])
  have shape : Normal d [] := lower_normal t []
  refine ⟨d,by rw [compiled,read]; rfl,?_⟩
  intro N budget
  obtain ⟨room,limit⟩ := Nat.max_le.mp budget
  refine ⟨by omega,⟨sites_ordered d checked,normal_sites shape 0 0,limit⟩,?_⟩
  intro test
  refine ⟨rfl,Nat.le_refl 2,shape,checked,⟨[],[],rfl,?_⟩,room,rfl,?_,rfl,?_⟩
  · simp [emptyFrame,cutTable]
  · simp [FitsFrame,emptyFrame]
  · simp [Holds]

def singleton (L : Ledger) (moves : List Move) (o : Output) : Config :=
  ⟨moves ++ [o.move],o.state,L,o.next⟩

def deferred : Control → Bool
  | .special .. => true
  | .proof t .. => match route t with | .other => true | _ => false

abbrev Handler := List Site → Nat → Config → Option Config

def block (extra : Handler) (P : List Site) (N : Nat) (z : Config) : Option Config :=
  if deferred z.control then extra P N z
  else match z.control with
    | .proof d ctx env data pos =>
      (direct P N z.board z.history d ctx env data pos).map (singleton z.labels z.history)
    | .special .. => none

def ExtStep (P : List Site) (test : EntryTest) (N : Nat) (z : Config) (o : Option Config) :=
  ∃ z', o = some z' ∧ StateOK P test N z' ∧ Proper z.history z'.history ∧ Extends z.labels z'.labels

theorem block_progress {z : Config} {extra : Handler}
    (p : ProgramOK P N) (h : StateOK P test N z)
    (rest : deferred z.control = true → ExtStep P test N z (extra P N z)) :
    ExtStep P test N z (block extra P N z) := by
  unfold block
  split
  · exact rest (by assumption)
  next handled =>
    obtain ⟨moves,s,L,c⟩ := z
    cases c with
    | special => exact (handled rfl).elim
    | proof t Γ w xs pc =>
      have used : route t ≠ .other := by
        intro eq
        apply handled
        simp [deferred,eq]
      obtain ⟨shape,active⟩ := h.ready
      obtain ⟨o,out,play,enabled⟩ := direct_progress p h.play used shape active
      have exec : Game.step N s o.move = some o.state := by
        have eq := play
        rw [run_append,h.play] at eq
        change ((Game.step N s o.move).bind fun t => some t) = some o.state at eq
        cases e : Game.step N s o.move <;> rw [e] at eq <;> exact eq
      have ticks : L.length ≤ o.state.archive.length := by
        apply Nat.le_trans h.ticks
        apply Nat.le_of_not_gt
        intro lt
        have hp := (retain_step exec).page (List.getElem?_eq_getElem lt)
        simp at hp
      refine ⟨singleton L moves o,?_,⟨play,ticks,enabled⟩,⟨[o.move],by simp,rfl⟩,Extends.refl _⟩
      change (direct P N s moves t Γ w xs pc).map _ = _
      rw [out]
      rfl

end TimeTravelZF.Aux.Replay
