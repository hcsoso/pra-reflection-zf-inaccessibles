import TimeTravelZF.BoundaryCommandSelect
import TimeTravelZF.BoundaryBookSites
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Selector
open TreeScan.Library (Site Reach advance paths)
open TreeScan.Library.Encode (code val)
open Theory.Compile.TowerReplay (start point atSite rules lookup locate)
variable {α υ depth nums : Nat} {child : Aux.Tree} {Γ : Aux.Ctx} {pc env : Term n}
variable {bs : List Bool} {P E fallback : Program 3}

open Aux (Tree containsAt_iff selectable_iff)
open Aux.Replay (Scoped)

/-- The checker tests membership at a witness. Its object bounds come
from the enclosing context, propagated through each edge of the path. -/
theorem scopeAlong {source target : Site} (path : Reach source bs target)
    (ok : source.tree.check source.objs source.nums source.gamma = true)
    (scope : Scoped source.objs source.nums source.gamma) :
    Scoped target.objs target.nums target.gamma := by
  induction path with
  | here => exact scope
  | keep _ ih =>
    simp only [Tree.check,Bool.and_eq_true,selectable_iff] at ok
    exact ih ok.2 (fun B mem => scope _ (ok.1 B mem))
  | left _ ih =>
    simp only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ih ok.1.2 (scope.cons ok.1.1)
  | right _ ih =>
    simp only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ih ok.2 (scope.cons ok.1.1)
  | unpack _ ih =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    dsimp only at scope
    have fit := scope _ ok.1
    simp only [Aux.F.Fits,Aux.F.obj,Aux.F.num,Nat.max_le] at fit
    apply ih ok.2
    apply Scoped.cons
    · exact scope.cons ⟨fit.1.2,fit.2.2⟩
    · exact ⟨fit.1.1,fit.2.1⟩
  | obj _ ih =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    dsimp only at scope
    have fit := scope _ ok.1
    simp only [Aux.F.Fits,Aux.F.obj,Aux.F.num] at fit
    exact ih ok.2 (scope.liftObj.cons ⟨by omega,fit.2⟩)
  | num _ ih =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    dsimp only at scope
    have fit := scope _ ok.1
    simp only [Aux.F.Fits,Aux.F.obj,Aux.F.num] at fit
    exact ih ok.2 (scope.liftNum.cons ⟨fit.1,by omega⟩)

theorem indicesFit (path : Reach (start k) bs (witnessSite α υ depth nums child Γ)) :
    α < depth ∧ υ < depth := by
  have sc := scopeAlong (path.append (.obj .here)) (Theory.Compile.TowerReplay.valid k).2
    (Theory.Compile.pagesScoped k)
  have fit := (sc _ (List.mem_cons_self ..)).1
  simp only [higherBody,Aux.F.obj] at fit
  omega

def bindings (path : Reach (start k) bs (witnessSite α υ depth nums child Γ))
    (room : Proof Δ (Internal.lower (size env) (.numeral depth))) :
    Proof Δ (.conj (Travel.slot env (.numeral υ) (Env.get env (.numeral υ)))
      (Travel.slot env (.numeral α) (Env.get env (.numeral α)))) :=
  .conjIntro (Inputs.available (extendBound room (Raise.numeralLe (υ+1) depth (indicesFit path).2)))
    (Inputs.available (extendBound room (Raise.numeralLe (α+1) depth (indicesFit path).1)))

def extendRoom (y : Term n) (room : Proof Δ (Internal.lower (size env) (.numeral depth))) :
    Proof Δ (Internal.lower (size (TreeScan.push y env)) (.numeral (depth+1))) :=
  replaceBound (sizeCons y env).symmEq (.refl _) (incBound room)

def enterObject {body : Aux.F} (y : Term n)
    (path : Reach (start k) bs ⟨.witness body child,depth,nums,Γ⟩)
    (atPC : Proof Δ (.eq pc (code ⟨.witness body child,depth,nums,Γ⟩)))
    (room : Proof Δ (Internal.lower (size env) (.numeral depth))) :
    Proof Δ (.conj (Internal.lower (size (TreeScan.push y env)) (.numeral (depth+1)))
      (Theory.Compile.TowerReplay.ready k (lhs pc)
        (val (Source.Quote.contextP (body :: Γ.map Aux.F.lift))) (size (TreeScan.push y env)))) := by
  have childPath := path.append (.obj .here)
  have larger := extendRoom y room
  have ready := Theory.Compile.TowerReplay.atDepth childPath larger
  have address : Proof Δ (.eq (lhs pc)
      (code ⟨child,depth+1,nums,body :: Γ.map Aux.F.lift⟩)) :=
    Library.Encode.resolve [false] (Library.Reach.obj .here) atPC
  exact .conjIntro larger (.conjIntro (TreeScan.transport address (.refl _) (.conjLeft ready))
    (Travel.Agreement.WidthScan.change address.symmEq (.refl _) (.conjRight ready)))

def cursor (k : Nat) (P E fallback : Program 3) (g i : Term n) :=
  Term.ternary P i (regs k (route k P E fallback) g i) g

def objects (k : Nat) (P E fallback : Program 3) (g i : Term n) :=
  Term.ternary E i (regs k (route k P E fallback) g i) g

def boundAt (k : Nat) (P E fallback : Program 3) (g i : Term n) (index : Nat) :=
  Env.get (objects k P E fallback g i) (.numeral index)

/-- The caller supplies the current address and frame invariant.
The driver makes the selection and reads the two bindings itself. -/
def execute (path : Reach (start k) bs (witnessSite α υ depth nums child Γ))
    (old : Proof Δ (current k (compile k (route k P E fallback)) g i))
    (atPC : Proof Δ (.eq (cursor k P E fallback g i) (code (witnessSite α υ depth nums child Γ))))
    (room : Proof Δ (Internal.lower (size (objects k P E fallback g i)) (.numeral depth)))
    (board : Proof Δ (.eq (here k (route k P E fallback) g i).board
      (chargedBody d b m (.unary .succ r) s)))
    (hj : Proof Δ (slotBound k (boundAt k P E fallback g i υ)))
    (hx : Proof Δ (Internal.lower (width k (chargedBody d b m r s))
      (.unary .succ (boundAt k P E fallback g i α))))
    (low : Proof Δ (Internal.lower (boundAt k P E fallback g i υ)
      (level k (chargedBody d b m r s) (boundAt k P E fallback g i α)))) :
    let pc := cursor k P E fallback g i
    let nextEnv := TreeScan.push (width k (chargedBody d b m r s)) (objects k P E fallback g i)
    Proof Δ (.conj (witnessResult k (route k P E fallback) g i d b m r s pc
      (objects k P E fallback g i) (boundAt k P E fallback g i υ) (boundAt k P E fallback g i α))
      (.conj (Internal.lower (size nextEnv) (.numeral (depth+1)))
        (Theory.Compile.TowerReplay.ready k (lhs pc)
          (val (Source.Quote.contextP (higherBody α υ :: Γ.map Aux.F.lift))) (size nextEnv)))) := by
  have slots := bindings path room
  exact .conjIntro (witnessDraw old (selected path atPC E fallback) atPC
    (.conjLeft slots) (.conjRight slots) board hj hx low) (enterObject _ path atPC room)

end Selector
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
