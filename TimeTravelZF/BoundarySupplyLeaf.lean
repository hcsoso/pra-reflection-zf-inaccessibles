import TimeTravelZF.BoundarySupplyPlayed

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

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Leaf

def context (term : Aux.Num) (Γ : Aux.Ctx) : Aux.Ctx :=
  (Aux.supply term 0).neg :: .bank 0 :: Γ

theorem valid (depth : Nat) (Γ : Aux.Ctx) (fit : Aux.width term ≤ nums) :
    (site 0 term (depth+1) nums (context term Γ)).Valid := by
  constructor
  · trivial
  · simp [site,context,Aux.Tree.check,Aux.containsAt_iff,fit]

def address (term : Aux.Num) (Γ : Aux.Ctx) : Program 3 :=
  (Source.Quote.addr (.bankSupply 0 term) (context term Γ)).apply₂ (.zero 3) (.zero 3)

def environment (k : Nat) (env : Program 3) :=
  (extendFrame false).apply₂ env (constNat 3 (k+2))

def entries (k : Nat) (denial tail : Program 3) :=
  nodeCode.apply₂ denial (nodeCode.apply₂ (Inputs.Test.term (tokenShape (n := 3) k)) tail)

def denied (term : Aux.Num) : Term n :=
  tagTerm 8 (val (Source.Quote.form (Aux.supply term 0)))

def different (term : Aux.Num) : Proof Δ (Formula.eq (denied term) (tagTerm 4 .zero)).neg := by
  apply Proof.impIntro
  have eq : Proof (.eq (denied term) (tagTerm 4 .zero) :: Δ)
      (.eq (denied term) (tagTerm 4 .zero)) := .logical (.premise .zero)
  exact .impElim (Travel.Anchor.distinct 8 4 (by decide))
    ((headEq _ _).symmEq.eqTrans ((Ledger.headEqOf eq).eqTrans (headEq _ _)))

def selectBank (atPC : Proof Δ (.eq pc (code (site 0 term depth nums (context term Γ)))))
    (denial tail : Term n) :
    Proof Δ (Travel.Exit.selected (TreeScan.ctx pc)
      (TreeScan.push denial (TreeScan.push (tokenShape k) tail)) (tagTerm 4 .zero) (tokenShape k)) := by
  have ctxEq := (TreeScan.ctxMap atPC).eqTrans
    ((Stock.addressContext (.bankSupply 0 term) (context term Γ) .zero .zero).eqTrans
      (Library.Encode.cons (Library.Encode.tag 8 (Library.Encode.ident (Source.Quote.form (Aux.supply term 0))))
        (Library.Encode.cons (Library.Encode.tag 4 Library.Encode.zero)
          (Library.Encode.ident (Source.Quote.contextP Γ)))))
  exact (mapTwo Lists.lookup (.refl _) (mapTwo _ ctxEq (.refl _))).eqTrans
    (Travel.Exit.older denial (different term) (Travel.Exit.newest _ _ _ _))

def entriesEq (k : Nat) (denial tail : Program 3) (v g : Term n) :
    Proof Δ (.eq (.ternary (entries k denial tail) .one v g)
      (TreeScan.push (.ternary denial .one v g)
        (TreeScan.push (tokenShape k) (.ternary tail .one v g)))) := by
  let ys := triple (.one : Term n) v g
  have tok : Proof Δ (.eq (.app (Inputs.Test.term (tokenShape (n := 3) k)) ys) (tokenShape k)) := by
    have h := Inputs.Test.termEq (Δ := Δ) ys (tokenShape (n := 3) k)
    simp only [tokenShape,Travel.Multi.row,Travel.Multi.triple,TreeScan.push,tagTerm,
      Term.subst_binary,numberSubst,Term.subst_zero] at h
    exact h
  exact binaryComp .nodeCode denial _ ys (.refl _) (binaryComp .nodeCode _ tail ys tok (.refl _))

def ready (k depth nums : Nat) (term : Aux.Num) (Γ : Aux.Ctx)
    (env denial tail fallback : Program 3) (p : Term n) :
    Proof Δ (conditions k (address term Γ) (environment k env) (entries k denial tail)
      fallback p 0 term depth nums (context term Γ)) := by
  let v := cutReg k (address term Γ) (environment k env) (entries k denial tail) fallback p
  let g := SourceBudget.input k p
  let ys := triple (.one : Term n) v g
  have atPC : Proof Δ (.eq (.ternary (address term Γ) .one v g)
      (code (site 0 term depth nums (context term Γ)))) :=
    binaryComp (Source.Quote.addr (.bankSupply 0 term) (context term Γ)) (.zero 3) (.zero 3)
      ys (.equation (.zero ys)) (.equation (.zero ys))
  have frame := binaryComp (Δ := Δ) (extendFrame false) env (constNat 3 (k+2)) ys
    (.refl _) (numeralEquation ys (k+2))
  have objs := (mapOne .leftCode (mapOne bindings frame)).eqTrans
    (Proof.conjLeft (Env.extendEq false (.ternary env .one v g) (.numeral (k+2))))
  exact .conjIntro atPC (.conjIntro
    ((mapTwo Lists.lookup (entriesEq k denial tail v g) (.refl _)).eqTrans
      (selectBank atPC _ _))
    ((mapTwo Lists.lookup objs (.refl .zero)).eqTrans (lookupFirst _ _)))

def leafInPRA (k : Nat) (term : Aux.Num) (Γ : Aux.Ctx)
    (env denial tail fallback : Program 3) : Proof (n := 0) []
    (.all (.all (played (.var 1) k (address term Γ) (environment k env) (entries k denial tail)
      fallback (.var 0) 0 term))) :=
  .allIntro (.allIntro (play (.var 1) (ready k 1 (Aux.width term) term Γ env denial tail fallback (.var 0))))

end Leaf
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
