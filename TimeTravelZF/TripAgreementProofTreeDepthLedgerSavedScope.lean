import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumRebase

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace SavedScope
open ObjectWalk
open Cert.Vault.Dynamic (reveal)

/-- Trace one free slot on the receiving side. The sender's formula may
have different indices, so the comparison must be followed on both sides. -/
def Reads (A : F) (j : Nat) :=
  ∀ {n : Nat} {Δ : List (Formula n)} {f x y : Term n},
    Proof Δ (Joint.inScope f (val (form A)) x y) → Proof Δ (inRange y (.numeral j))

variable {A B : F} {j : Nat}

def atomRight {k : Nat} (lo : k ≤ 2) (i j : Nat)
    (code : form A = fixed k (mk (lit i) (lit j))) : Reads A j := by
  intro n Δ f x y h
  rw [code] at h
  have eq := Encode.tag (Δ := Δ) k (Encode.join (numeralEquation Encode.args i)
    (numeralEquation Encode.args j))
  have cmp := Minimum.compareChange (.refl f) eq.symmEq h
  have pts := Facts.pairPoints lo cmp ((Proof.conjLeft (expose cmp)).eqTrans (headEq _ _))
  have live := Joint.present (x := y) (Proof.conjRight (Joint.forced (.conjRight pts)))
  exact replaceBound (.refl _) (mapOne .succ (rightField k _ _)) live

def negative (read : Reads A j) : Reads (.neg A) j := by
  intro n Δ f x y h
  have eq := Encode.tag (Δ := Δ) 8 (Encode.ident (form A))
  have cmp := Minimum.compareChange (.refl f) eq.symmEq h
  have e := reveal (j := 7) ((Proof.conjLeft (expose cmp)).eqTrans (headEq _ _))
  exact read (f := tl f) (x := x) (Pass.underNeg (Minimum.compareChange e.symmEq (.refl _) cmp))

def binder (read : Reads A (j+1)) : Reads (.ex A) j := by
  intro n Δ f x y h
  have eq := Encode.tag (Δ := Δ) 10 (Encode.ident (form A))
  have cmp := Minimum.compareChange (.refl f) eq.symmEq h
  have e := reveal (j := 9) ((Proof.conjLeft (expose cmp)).eqTrans (headEq _ _))
  have child := Joint.openScope (x := x) (y := y) .zero .zero
    (Minimum.compareChange e.symmEq (.refl _) cmp)
  have live := read (f := tl f) (x := push .zero x) (y := push .zero y) child
  exact Inst.strip (replaceBound (sizeCons _ _) (.refl _) live)

def children (h : Proof Δ (Joint.inScope f (val (form (.conj A B))) x y)) :
    Proof Δ (.conj (Joint.inScope (lhs f) (val (form A)) x y)
      (Joint.inScope (rhs f) (val (form B)) x y)) := by
  have eq := Encode.tag (Δ := Δ) 9 (Encode.join (Encode.ident (form A)) (Encode.ident (form B)))
  have cmp := Minimum.compareChange (.refl f) eq.symmEq h
  have e := Cert.Vault.Dynamic.Project.splitPair (j := 8) ((Proof.conjLeft (expose cmp)).eqTrans (headEq _ _))
  exact Pass.underBoth (Minimum.compareChange e.symmEq (.refl _) cmp)

def first (read : Reads A j) : Reads (.conj A B) j := by
  intro n Δ f x y h
  exact read (f := lhs f) (x := x) (.conjLeft (children (A := A) (B := B) (x := x) (y := y) h))

def second (read : Reads B j) : Reads (.conj A B) j := by
  intro n Δ f x y h
  exact read (f := rhs f) (x := x) (.conjRight (children (A := A) (B := B) (x := x) (y := y) h))

def raw : Reads (belongsAt 1 6) 6 :=
  binder (first (atomRight (A := .mem 0 7) (k := 1) (by decide) 0 7 rfl))

/-- In the ordered pair, take the reverse implication defining the
singleton, then its first disjunct. Five binders shift slot 4 to 9. -/
def joined : Reads (sameAt 4 1) 4 :=
  binder (second (binder (second (binder (binder (first (negative (binder
    (negative (second (negative (first (negative (first (negative
      (atomRight (A := .eq 0 9) (k := 0) (by decide) 0 9 rfl))))))))))))))))

def required (read : Reads A j) (denied : A.neg ∈ Γ)
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (sub : Proof Δ (Travel.sub (val (Encode.env Γ)) ctx)) :
    Proof Δ (Internal.lower (size (Env.obj w)) (.numeral (j+1))) := by
  have hit := memberBridge (presentAt (Encode.ident (Δ := Δ) (Encode.env Γ)) denied
    (Encode.tag 8 (Encode.ident (form A))))
  have D := Context.call (Context.select (Store.current (Store.atRestriction old sub)) hit)
  exact read (y := Env.obj w) (.conjRight (.conjRight (.conjRight (.conjRight D))))

end SavedScope
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
