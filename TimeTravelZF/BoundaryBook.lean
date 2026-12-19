import TimeTravelZF.BoundaryTheoryCut
import TimeTravelZF.BoundaryLimited
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Compile
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement Lowering
variable {n : Nat} {Δ : List (Formula n)} {p a g t b x y l r : Term n}

open Aux.Boundary

theorem nodeFits : (node (localCollect 0)).Fits 1 0 := by
  have y := inputGraph.fits (n := 6) (m := 0) (i := 1) (q := 0) (f := 3)
    (by decide) (by decide) (by decide)
  simp only [Boundary.node,bankBelow,localRoofs,higher,localCollect,rawQ,Boundary.bound,lowHit,
    rawAnswer,F.all,F.Fits,F.obj,F.num,Nat.reduceAdd] at y ⊢
  omega

theorem towerFits (k : Nat) : (tower (localCollect 0) k).Fits 1 0 := by
  induction k with
  | zero => exact nodeFits
  | succ k ih =>
    have h := nodeFits
    rw [tower]
    simp only [F.Fits,F.obj,F.num] at ih h ⊢
    omega

theorem hypothesisFits (k : Nat) : (hypothesis k).Fits 0 0 := by
  have h := towerFits k
  simp only [hypothesis,F.Fits,F.obj,F.num] at h ⊢
  omega

def pages (k : Nat) : Ctx := [(assumption k).neg,hypothesis k]
def manuscript (k : Nat) : Der 0 0 (pages k) := (Aux.Bounded.verified k).val

theorem manuscriptAllowed (k : Nat) : Aux.Allowed (manuscript k).erase :=
  (Aux.Bounded.verified k).property

theorem pagesScoped (k : Nat) : Aux.Replay.Scoped 0 0 (pages k) := by
  intro A h
  rcases List.mem_cons.mp h with rfl | last
  · exact assumptionFits k
  rw [List.mem_singleton.mp last]
  exact hypothesisFits k

def bookProgram (k : Nat) := Source.Quote.addr (manuscript k).erase (pages k)
def bookRaw (k : Nat) : Term n := .binary (bookProgram k) .zero .zero
def bookRoot (k : Nat) : Term n := lowered (bookRaw k)
def asserted (k : Nat) : Term n := ClosedUse.form (assumption k)
def base (k : Nat) : Term n := push (ClosedUse.form (hypothesis k)) .zero
def bookContext (k : Nat) : Term n := deniedCtx (asserted k) (base k)

def rootContext (k : Nat) : Proof Δ (.eq (ctx (bookRoot k)) (bookContext k)) := by
  let xs : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
  exact (lowerContext _).eqTrans ((Stock.addressContext (manuscript k).erase (pages k)
    .zero .zero).eqTrans (binaryComp .nodeCode _ _ xs (fixedEq 8 (.refl _))
      (binaryComp .nodeCode _ _ xs (.refl _) (numeralEquation xs 0))))

def rootWidth (k : Nat) : Proof Δ (WidthScan.valid (bookRoot k) .zero) :=
  WidthScan.Compiler.loweredBook (manuscript k).erase (pages k)
    (manuscript k).checked (pagesScoped k) (fitOfGap (zeroAdd .zero))

end TimeTravelZF.Inaccessible.Theory.Compile
