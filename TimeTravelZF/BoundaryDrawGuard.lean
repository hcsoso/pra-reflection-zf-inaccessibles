import TimeTravelZF.BoundaryBatchProof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}

variable {xs : Fin 3 → Term n} {f q : Program 3}

def require (h : Proof Δ (nonzeroTerm (.app (ifOne f q Code.no) xs))) :
    Proof Δ (.eq (.app f xs) .one) × Proof Δ (nonzeroTerm (.app q xs)) := by
  have e : Proof Δ (.eq (.app f xs) .one) := by
    refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
    exact .absurd (.impElim (PRA.under _ h)
      (Orient.selectNo (.logical (.premise .zero)) (numeralEquation xs 0)))
  exact ⟨e,liveEq (Orient.selectYes e (.refl _)) h⟩

def guardStep (e : Proof Δ (.eq (.app f xs) x))
    (h : Proof Δ (nonzeroTerm (.app (ifZero.apply₃ f Code.no q) xs))) :
    Proof Δ (nonzeroTerm x) × Proof Δ (nonzeroTerm (.app q xs)) := by
  have eq := ternaryComp .ifZero _ _ q xs e (numeralEquation xs 0) (.refl _)
  have pos := needLive (liveEq eq h)
  exact ⟨pos,liveEq (eq.eqTrans (passLive pos)) h⟩

def requirePos (e : Proof Δ (.eq (.app f xs) x))
    (h : Proof Δ (nonzeroTerm (.app (ifLt Code.no f q Code.no) xs))) :
    Proof Δ (nonzeroTerm x) × Proof Δ (nonzeroTerm (.app q xs)) :=
  guardStep ((binaryComp .sub _ _ xs e (numeralEquation xs 0)).eqTrans (subZero x)) h

def guardPin (h : Proof Δ (.eq (.app Code.checkPin (args N s x k)) .one)) :
    Proof Δ (permits s x) := by
  let P := Formula.eq (amount s) .one
  let Q := nonzeroTerm (pin s)
  let Γ := Q :: P :: Δ
  let ys := args N s x k
  have f := projections (Δ := Γ) N s x k
  have one : Proof Γ P := .logical (.premise (.succ .zero))
  have live : Proof Γ Q := .logical (.premise .zero)
  have ptr := f.pointer.eqTrans (.impElim (zeroCases _) live)
  have val := binaryComp Lists.member _ _ ys f.down
    (binaryComp .pairCode _ _ ys f.start (unaryComp .pred _ ys f.pointer))
  have e : Proof Γ (.eq (.app Code.checkPin ys)
      (.binary Lists.member (below s) (top s x))) :=
    Orient.selectYes (f.budget.eqTrans one) (takeSucc _ _ _ ys ptr val)
  exact .impIntro (.impIntro (e.symmEq.eqTrans (PRA.under Q (PRA.under P h))))

def guardDraw (h : Proof Δ (nonzeroTerm (.ternary Draw.program N s (Target.pair x k)))) :
    DrawReady Δ s x × Proof Δ (nonzeroTerm k) := by
  let ys := args N s x k
  let mid := Draw.insertRun.apply₃ Code.count (pairCode.apply₂ Code.prepare Code.base) (.proj 0)
  let out := Program.succ.apply₁ (Draw.roofRun.apply₃ Code.count mid (.proj 0))
  have test := require (f := Code.test ceilings) (q := ifOne Code.checkPin out Code.no) (xs := ys) h
  have pin := (require test.2).1
  have f := projections (Δ := Δ) N s x k
  let base := ifLt Code.base (Lists.size.apply₁ Code.dots)
    (ifLt Code.no (ceilings.apply₃ Code.dots (rightCode.apply₁ Code.graph) Code.base)
      (ifLt Code.no Code.budget Code.yes Code.no) Code.no) Code.no
  have pos := requirePos (q := base) f.length (liveEq test.1.symmEq (.succNotZero _))
  have idx := guardStep (q := ifLt Code.no
    (ceilings.apply₃ Code.dots (rightCode.apply₁ Code.graph) Code.base)
    (ifLt Code.no Code.budget Code.yes Code.no) Code.no)
    (binaryComp .sub _ _ ys (unaryComp Lists.size _ ys f.ds) f.start) pos.2
  have ce := requirePos (q := ifLt Code.no Code.budget Code.yes Code.no)
    (ternaryComp ceilings _ _ _ ys f.ds f.down f.start) idx.2
  have budget := requirePos (q := Code.yes) f.budget ce.2
  exact ⟨⟨bigger idx.1,ce.1,budget.1,guardPin pin⟩,pos.1⟩

end TimeTravelZF.Inaccessible.Deduction.Sequence
