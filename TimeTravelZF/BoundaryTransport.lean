import TimeTravelZF.BoundarySimulation
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Script.Scan Zero.PR

def systems : Pairing := ⟨seedCode,boardMoves.d,boardMoves.t,Machine.init 0,
  Machine.advance 0 (Machine.travelCode 0)⟩

def original := onHistories boardMoves.legal

def sourceLive (seed : Program 1) (d t : Program 3) (h N : Term n)
    (ok : Proof Δ (.eq (.binary (Program.Replay.legal seed d t) N h) .one)) :
    Proof Δ (nonzeroTerm (.binary (Program.Replay.replay seed d t) h N)) := by
  let r := Program.Replay.replay seed d t
  let xs : Fin 2 → Term n := Fin.cases N (Fin.cases h Fin.elim0)
  let P := Formula.eq (.binary r h N) .zero
  have eq : Proof (P :: Δ) (.eq (.app (r.apply₂ (.proj 1) (.proj 0)) xs) .zero) :=
    (binaryComp r (.proj 1) (.proj 0) xs (.equation (.proj 1 xs))
      (.equation (.proj 0 xs))).eqTrans assumeEq
  have bad := takeZero _ (constNat 2 0) (constNat 2 1) xs eq (numeralEquation xs 0)
  exact .impIntro (.impElim (.succNotZero .zero) ((PRA.under P ok.symmEq).eqTrans bad))

variable {rel : Program 3}

def transferAt (L : systems.Local rel) (f : Program 3) (b p i : Term n)
    (ok : Proof Δ (original.accepts f b p i)) :
    Proof Δ ((game 0).accepts (translator f) (.unary .succ b) p i) :=
  translated f (.unary .succ b) p i (L.replay f b p i
    (sourceLive seedCode boardMoves.d boardMoves.t _ _ ok))

private theorem casesPos {k : Nat} {α : Type} {a : α} {next : Fin k → α} {i : Fin (k+1)}
    (h : i ≠ 0) : Fin.cases a next i = next (i.pred h) := by
  refine Fin.cases (fun hx => False.elim (hx rfl)) ?_ i h
  intro j hj
  rfl

def AtAll (old new : GameCode) (f g : Program 3) :=
  ∀ {n : Nat} {Δ : List (Formula n)} (b p i : Term n),
    Proof Δ (old.accepts f b p i) → Proof Δ (new.accepts g (.unary .succ b) p i)

/-- Specialize the new stopping axiom one budget higher. Its rejected
length is a witness for rejection in the original stopping instance. -/
def stopMap (old new : GameCode) (f g : Program 3) (h : AtAll old new f g) :
    Proof [] (.imp (stop new g) (stop old f)) := by
  refine .impIntro (.allIntro (.allIntro ?_))
  let Δ := [(stop new g).weaken.weaken]
  have hs : Proof Δ (stop new g).weaken.weaken := .logical (.premise .zero)
  have hp : Proof Δ (.all (.ex (new.accepts g (.var 1) (.var 3) (.var 0)).neg)) := by
    simpa (disch := decide) [casesPos,stop,GameCode.accepts,Formula.weaken,Formula.neg,
      Formula.instantiate,Formula.rename,Formula.subst,Term.rename,Term.subst,
      Fin.cases_zero,Fin.cases_succ] using Proof.allElim (.var 1) hs
  have hb : Proof Δ (.ex (new.accepts g (.unary .succ (.var 1)) (.var 2) (.var 0)).neg) := by
    simpa (disch := decide) [casesPos,GameCode.accepts,Formula.neg,Formula.instantiate,
      Formula.subst,Term.rename,Term.subst,Fin.cases_zero,Fin.cases_succ] using
      Proof.allElim (.unary .succ (.var 0)) hp
  refine .exElim hb (.exIntro (.var 0) ?_)
  let fail := (new.accepts g (n := 3) (.unary .succ (.var 1)) (.var 2) (.var 0)).neg
  have out : Proof (fail :: Δ.map Formula.weaken) (old.accepts f (.var 1) (.var 2) (.var 0)).neg :=
    .impIntro (.impElim (.logical (.premise (.succ .zero)))
      (h _ _ _ (.logical (.premise .zero))))
  simpa (disch := decide) [fail,Δ,casesPos,GameCode.accepts,Formula.neg,Formula.instantiate,Formula.weaken,
    Formula.rename,Formula.subst,Term.rename,Term.subst,Fin.cases_zero,Fin.cases_succ] using out

def transport (L : systems.Local rel) {A : Formula 0} :
    WithStop original A → WithStop (game 0) A
  | .pra h => .pra h
  | .instanceFor f =>
    .mp (.pra (stopMap original (game 0) f (translator f) (transferAt L f)))
      (.instanceFor (translator f))
  | .mp h a => .mp (transport L h) (transport L a)

end TimeTravelZF.Inaccessible.Deduction
