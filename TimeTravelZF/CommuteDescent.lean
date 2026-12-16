import TimeTravelZF.CommuteChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Commute
open Script.Scan ZF.Bisimulation
open Rename (key Sync agrees depth)

variable {a b r k t w d x y : Term n} {s : Program 2}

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
  .impElim h.lost (Rename.Sync.atom s j lt h.sync)

def stepAt (s : Program 2) (a r k t w d : Term n)
    (h : Proof Δ ((descent s).good (request a r k t w d)).neg) :
    Proof Δ ((descent s).Falls (request a r k t w d)) := by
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

def step (s : Program 2) : (descent s).Step := by
  intro m Γ q h
  let a := Term.unary .leftCode q
  let u := Term.unary .rightCode q
  let b := Term.unary .leftCode u
  let v := Term.unary .rightCode u
  let c := Term.unary .leftCode v
  let d := Term.unary .rightCode v
  have e : Proof Γ (.eq (request a (.unary .leftCode b) (.unary .leftCode c)
      (.unary .rightCode b) (.unary .rightCode c) d) q) :=
    (mapTwo .pairCode (.refl a) ((mapTwo .pairCode (PairRange.allPairs b)
      ((mapTwo .pairCode (PairRange.allPairs c) (.refl d)).eqTrans (PairRange.allPairs v))).eqTrans
      (PairRange.allPairs u))).eqTrans (PairRange.allPairs q)
  exact moveFall e.symmEq (stepAt s _ _ _ _ _ _ (moveBad e.symmEq h))

def uniform (s : Program 2) (u : Sync Δ a r k t w) (valid : Proof Δ (fitsAt d a)) :
    Proof Δ (agrees s a r k t w) :=
  success u valid ((descent s).certify (step s) (request a r k t w d))

def targetRename (s : Program 2) : Program 2 :=
  (paramCourse (Rename.Target.step s)).apply₂ (pairCode.apply₂ (.proj 0) (.proj 0)) pairCode

def targetLift : Program 1 := (targetRename liftIndex).apply₂ (.proj 0) (.zero 1)

def launch (s : Program 2) (a b : Term n) :
    Proof Δ (.eq (.binary (targetRename s) a b) (Rename.Target.entry s a a (Rename.key a b))) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  have i : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  exact binaryComp (paramCourse (Rename.Target.step s)) _ .pairCode xs
    (binaryComp .pairCode _ _ xs i i) (.refl _)

def renameFormula (s : Program 2) (b : Term n) (valid : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (rendered (.binary (formulaRename s) a b))
      (.binary (targetRename s) (rendered a) b)) :=
  (mapOne (Source.render templates) (Rename.launch s a b)).eqTrans
    ((uniform s (Rename.Sync.start a b) valid).eqTrans (launch s _ b).symmEq)

def liftFormula (valid : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (rendered (.unary formulaLift a)) (.unary targetLift (rendered a))) := by
  let xs : Fin 1 → Term n := Fin.cases (rendered a) Fin.elim0
  have h := (binaryComp (Δ := Δ) (targetRename liftIndex) (.proj 0) (.zero 1) xs
    (.equation (.proj 0 xs)) (.equation (.zero xs))).eqTrans (launch _ _ _)
  exact (mapOne (Source.render templates) (Rename.liftLaunch a)).eqTrans
    ((uniform liftIndex (Rename.Sync.start a .zero) valid).eqTrans h.symmEq)

end TreeScan.Commute
end TimeTravelZF.Aux.Replay.Numeric.Internal
