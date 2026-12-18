import TimeTravelZF.BoundaryCommandWitness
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

/-- Inspect the proof once, before compiling the program. All occurrences
of the same address execute the same code, even if reached by different paths. -/
def isHigher : Site → Bool
  | ⟨.witness (.conj (.prec 0 (_+1)) (.conj (.roof 0) (.prec (_+1) 0))) _,_,_,_⟩ => true
  | _ => false

theorem shapeOf {site : Site} (h : isHigher site = true) :
    ∃ α υ depth nums child Γ, site = witnessSite α υ depth nums child Γ := by
  unfold isHigher at h
  split at h
  · exact ⟨_,_,_,_,_,_,rfl⟩
  · contradiction

def table (k : Nat) := (paths (Theory.Compile.interior k)).filter
  (fun bs => isHigher (bs.foldl Library.advance (start k)))

theorem listed (path : Reach (start k) bs (witnessSite α υ depth nums child Γ)) :
    bs ∈ table k := by
  refine List.mem_filter.mpr ⟨path.mem,?_⟩
  rw [path.read]
  rfl

structure Entry (k : Nat) (bs : List Bool) where
  a : Nat
  u : Nat
  depth : Nat
  nums : Nat
  child : Aux.Tree
  gamma : Aux.Ctx
  path : Reach (start k) bs (witnessSite a u depth nums child gamma)

def unpackSite {site : Site} (path : Reach (start k) bs site)
    (h : isHigher site = true) : Entry k bs := by
  unfold isHigher at h
  split at h
  · exact ⟨_,_,_,_,_,_,path⟩
  · contradiction

def recoverSite (mem : bs ∈ table k) : Entry k bs :=
  unpackSite (Theory.Compile.TowerReplay.read (k := k) (List.mem_filter.mp mem).1).1
    (List.mem_filter.mp mem).2

def test (k : Nat) (P : Program 3) :=
  (lookup k (table k)).apply₃ P (.zero 3) (.zero 3)
def route (k : Nat) (P E fallback : Program 3) :=
  ifOne (test k P) (driverAt P E) fallback

def testEq (k : Nat) (P : Program 3) (i z g : Term n) :
    Proof Δ (.eq (.ternary (test k P) i z g)
      (.ternary (lookup k (table k)) (.ternary P i z g) .zero .zero)) :=
  ternaryComp _ _ _ _ (triple i z g) (.refl _) (.equation (.zero _)) (.equation (.zero _))

def hit (path : Reach (start k) bs (witnessSite α υ depth nums child Γ))
    (atPC : Proof Δ (.eq (.ternary P i z g) (code (witnessSite α υ depth nums child Γ)))) :
    Proof Δ (.eq (.ternary (test k P) i z g) .one) :=
  (testEq k P i z g).eqTrans (Theory.Compile.TowerReplay.intro _ bs _ _
    (listed path) (atPC.eqTrans (atSite path).symmEq))

def miss (absent : Proof Δ (Formula.eq (.ternary (test k P) i z g) .one).neg)
    (E fallback : Program 3) :
    Proof Δ (.eq (.ternary (route k P E fallback) i z g) (.ternary fallback i z g)) :=
  Orient.selectNo (xs := triple i z g) absent (.refl _)

def casesHit {goal : Formula n}
    (ok : Proof Δ (.eq (.ternary (test k P) i z g) .one))
    (cases : ∀ bs α υ depth nums child Γ,
      Reach (start k) bs (witnessSite α υ depth nums child Γ) →
      Proof Δ (.imp (.eq (.ternary P i z g) (code (witnessSite α υ depth nums child Γ))) goal)) :
    Proof Δ goal := by
  refine Theory.Compile.TowerReplay.elim (table k) ((testEq k P i z g).symmEq.eqTrans ok) ?_
  intro bs mem
  obtain ⟨α,υ,d,m,c,G,path⟩ := recoverSite mem
  exact .impIntro (.impElim (PRA.under _ (cases bs α υ d m c G path))
    (Proof.eqTrans assumeEq (atSite path)))

def selected (path : Reach (start k) bs (witnessSite α υ depth nums child Γ))
    (atPC : Proof Δ (.eq (.ternary P i z g) (code (witnessSite α υ depth nums child Γ))))
    (E fallback : Program 3) :
    Proof Δ (.eq (.ternary (route k P E fallback) i z g)
      (requestAt (.ternary P i z g) (.ternary E i z g))) :=
  Orient.selectYes (xs := triple i z g) (hit path atPC)
    ((binaryComp witnessCode P E (triple i z g) (.refl _) (.refl _)).eqTrans (witnessEq _ _))

end Selector
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
