import TimeTravelZF.FusionChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Fusion
open Script.Scan ZF.Bisimulation Rename
open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)

variable {a b r k t w d x y : Term n} {s : Scheme}

def moveFall {q v : Term n} (eq : Proof Δ (.eq q v))
    (h : Proof Δ ((descent s).Falls v)) : Proof Δ ((descent s).Falls q) := by
  have e := mapOne (next s) eq
  refine .conjIntro (.impIntro (.impElim (PRA.under _ (Proof.conjLeft h)) ?_)) ?_
  · exact (mapOne (test s) (PRA.under _ e.symmEq)).eqTrans assumeEq
  · exact replaceBound (mapOne .leftCode eq.symmEq) (mapOne .succ (mapOne .leftCode e.symmEq))
      (.conjRight h)

def moveBad {q v : Term n} (eq : Proof Δ (.eq q v))
    (h : Proof Δ ((descent s).good q).neg) : Proof Δ ((descent s).good v).neg :=
  .impIntro (.impElim (PRA.under _ h) ((mapOne (test s) (PRA.under _ eq)).eqTrans assumeEq))

def atomicImpossible (j : Nat) (lt : j < 2)
    (h : Failure Δ s (joinCode j x y) r k t w d) : Proof Δ .falsum :=
  .impElim h.lost (Sync.atom s j lt h.sync)

def stepAt (s : Scheme) (a r k t w d : Term n)
    (h : Proof Δ ((descent s).good (Commute.request a r k t w d)).neg) :
    Proof Δ ((descent s).Falls (Commute.request a r k t w d)) := by
  refine byFormula (failure h).valid ?_
  intro j lt
  refine .impIntro ?_
  have e : Proof (Formula.eq a (tagTerm j (tl a)) :: Δ) (.eq a (tagTerm j (tl a))) := assumeEq
  have eq := Lift.moveRequest (Rename.key r t) (Rename.key k w) d e
  have bad := moveBad eq (PRA.under _ h)
  refine moveFall eq ?_
  match j with
  | 0 =>
    have p := Lift.moveRequest (Rename.key r t) (Rename.key k w) d (syntaxPair (Δ := Formula.eq a (tagTerm 0 (tl a)) :: Δ) 0 (tl a))
    exact .absurd (atomicImpossible 0 (by decide) (failure (moveBad p bad)))
  | 1 =>
    have p := Lift.moveRequest (Rename.key r t) (Rename.key k w) d (syntaxPair (Δ := Formula.eq a (tagTerm 1 (tl a)) :: Δ) 1 (tl a))
    exact .absurd (atomicImpossible 1 (by decide) (failure (moveBad p bad)))
  | 2 => exact negFall (failure bad)
  | 3 =>
    have p := Lift.moveRequest (Rename.key r t) (Rename.key k w) d (syntaxPair (Δ := Formula.eq a (tagTerm 3 (tl a)) :: Δ) 3 (tl a))
    exact moveFall p (joinFall (failure (moveBad p bad)))
  | 4 => exact existsFall (failure bad)
  | j+5 => exact False.elim (by omega)

def step (s : Scheme) : (descent s).Step := by
  intro m Γ q h
  let a := Term.unary .leftCode q
  let u := Term.unary .rightCode q
  let b := Term.unary .leftCode u
  let v := Term.unary .rightCode u
  let c := Term.unary .leftCode v
  let d := Term.unary .rightCode v
  have e : Proof Γ (.eq (Commute.request a (.unary .leftCode b) (.unary .leftCode c)
      (.unary .rightCode b) (.unary .rightCode c) d) q) :=
    (mapTwo .pairCode (.refl a) ((mapTwo .pairCode (PairRange.allPairs b)
      ((mapTwo .pairCode (PairRange.allPairs c) (.refl d)).eqTrans (PairRange.allPairs v))).eqTrans
      (PairRange.allPairs u))).eqTrans (PairRange.allPairs q)
  exact moveFall e.symmEq (stepAt s _ _ _ _ _ _ (moveBad e.symmEq h))

def uniform (s : Scheme) (u : Sync Δ s a r k t w) (valid : Proof Δ (fitsAt d a)) :
    Proof Δ (agrees s a r k t w) :=
  success u valid ((descent s).certify (step s) (Commute.request a r k t w d))

def start (s : Scheme) (valid : Proof Δ (fitsAt d a))
    (room : Room Δ (Transfer.atMap s.first a) t w)
    (lev : Proof Δ (.eq (depth w t) (.numeral s.offset)))
    (dat : Proof Δ (.eq (.unary .rightCode w) (.numeral s.arg))) :
    Proof Δ (.eq (Rename.entry s.second (Transfer.atMap s.first a) t w)
      (Transfer.atMap s.direct a)) := by
  have e := Rename.launch (Δ := Δ) s.first a .zero
  have z : Proof Δ (.eq (depth (Rename.key a .zero) a) .zero) :=
    (mapTwo .sub (pairFields.left a .zero) (.refl a)).eqTrans (diffSelf _)
  have u : Sync Δ s a a (Rename.key a .zero) t w :=
    ⟨Rename.initial _ _,room.change e,lev.eqTrans
      ((mapTwo .add z (.refl (.numeral s.offset))).eqTrans (zeroAdd _)).symmEq,
      pairFields.right _ _,dat⟩
  exact (Sync.rewrite s t w e).eqTrans ((uniform s u valid).eqTrans
    (Rename.launch s.direct a .zero).symmEq)

def full (s : Scheme) (base : s.offset = 0) (valid : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (.binary (formulaRename s.second) (Transfer.atMap s.first a) (.numeral s.arg))
      (Transfer.atMap s.direct a)) := by
  let b := Transfer.atMap s.first a
  let v := Term.numeral (n := n) s.arg
  refine (Rename.launch s.second b v).eqTrans
    (start s valid (Rename.initial b v) ?_ (pairFields.right _ _))
  rw [base]
  exact (mapTwo .sub (pairFields.left b v) (.refl b)).eqTrans (diffSelf _)

end TreeScan.Fusion

end TimeTravelZF.Aux.Replay.Numeric.Internal
