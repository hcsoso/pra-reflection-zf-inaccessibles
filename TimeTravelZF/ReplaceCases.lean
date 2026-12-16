import TimeTravelZF.ReplaceDepth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Replace
open Script.Scan Lowering ZF.Bisimulation Witness
open Source.Family (atom pairP uniqueP functionalP outputP imageP hitP boundP filterP)
open Source.Schema (selectP relationP prepend)
open Separate (Change lifting opening)
open Transfer (atMap)
local notation "C" => Source.Matrix.cons

variable {a b d k x y : Term n} {xs : Fin 2 → Term n}
variable {s p g u v f h : Program 2} {q : Program 3}
variable {c j l m : Nat} {σ : Nat → Nat}

open Source.Clause (symmClosed congrClosed)
open Separate.Leaf (transKeys edgeKeys roofKeys insertKeys)

/-- The alternatives after arithmetic leaves. The two ranges of weakening
lengths in the compiler share one case. The result on each child is always
computed with the entire scanner. -/
inductive Branch : Program 3 → Type where
  | clash : Branch clashRule
  | cut : Branch cutRule
  | unpack : Branch unpackRule
  | split : Branch splitRule
  | inserted : Branch insertedRule
  | witness : Branch witnessRule
  | freshKeep : Branch Fresh.keepRule
  | freshLeaf : Branch Fresh.leafRule
  | inst : Branch Inst.rule
  | diagonal : Branch (ClosedUse.rule Source.diagonalLeaf)
  | axiomLeaf (j : Nat) (lt : j < 7) : Branch (ClosedUse.rule (Ax.leaf j))
  | single : Branch Single.rule
  | keep (m : Nat) (lo : 0 < m) (hi : m ≤ 32) : Branch (Keep.rule m)
  | symmetry : Branch (ClosedUse.rule symmClosed)
  | congrEq : Branch (ClosedUse.rule (congrClosed .eq))
  | congrMem : Branch (ClosedUse.rule (congrClosed .mem))
  | trans : Branch (Separate.Leaf.rule 10 transKeys)
  | edge : Branch (Separate.Leaf.rule 11 edgeKeys)
  | roof : Branch (Separate.Leaf.rule 17 roofKeys)
  | insert : Branch (Separate.Leaf.rule 18 insertKeys)
  | collection : Branch Replace.rule
  | raw : Branch rawBook.gateP
  | join : Branch joinBook.gateP

inductive Alternatives : Program 3 → Type where
  | stop : Alternatives (.zero 3)
  | cons {r t : Program 3} : Branch r → Alternatives t → Alternatives (eitherP r t)

def keepCases {r : Program 3} (tail : Alternatives r) (m : Nat) (hi : m ≤ 32) :
    Alternatives (Witness.append m r) := by
  match m with
  | 0 => exact tail
  | m+1 => exact .cons (.keep (m+1) (by omega) hi) (keepCases tail m (by omega))

def bookCases {r : Program 3} (tail : Alternatives r) (m : Nat) (hi : m ≤ 7) :
    Alternatives (Ax.includeBooks r m) := by
  match m with
  | 0 => exact tail
  | m+1 => exact .cons (.axiomLeaf m hi) (bookCases tail m (by omega))

def tailProgram :=
  let t := Separate.extras (more (books (.zero 3)))
  let r := Clauses.books (Witness.append 10 t)
  Ax.includeBooks (eitherP Single.rule (eitherP (Keep.rule 3) r)) 7

def tailCases : Alternatives tailProgram := by
  have last : Alternatives (more (books (.zero 3))) := .cons .collection (.cons .raw (.cons .join .stop))
  have leaves : Alternatives (Separate.extras (more (books (.zero 3)))) :=
    .cons .trans (.cons .edge (.cons .roof (.cons .insert (keepCases last 32 (by decide)))))
  exact bookCases (.cons .single (.cons (.keep 3 (by decide) (by decide))
    (.cons .symmetry (.cons .congrEq (.cons .congrMem (keepCases leaves 10 (by decide))))))) 7 (by decide)

def restProgram :=
  eitherP clashRule (eitherP cutRule (eitherP unpackRule (eitherP splitRule
    (eitherP insertedRule (eitherP witnessRule (eitherP Fresh.keepRule
      (eitherP Fresh.leafRule (eitherP Inst.rule
        (eitherP (ClosedUse.rule Source.diagonalLeaf) tailProgram)))))))))

def restCases : Alternatives restProgram :=
  .cons .clash (.cons .cut (.cons .unpack (.cons .split (.cons .inserted
    (.cons .witness (.cons .freshKeep (.cons .freshLeaf (.cons .inst (.cons .diagonal tailCases)))))))))

variable {R : Formula n}
def BranchProofs (q : Program 3) (Δ : List (Formula n)) (x y : Term n) (R : Formula n) :=
  ∀ {r : Program 3}, Branch r → Proof Δ (.imp (enabled r q x y) R)

def dispatch {r : Program 3} (alts : Alternatives r)
    (steps : BranchProofs q Δ x y R) : Proof Δ (.imp (enabled r q x y) R) := by
  match alts with
  | .stop =>
    have h : Proof (enabled (.zero 3) q x y :: Δ) (enabled (.zero 3) q x y) :=
      .logical (.premise .zero)
    exact .impIntro (.absurd (.impElim (.succNotZero .zero)
      ((Proof.conjRight h).symmEq.eqTrans (.equation (.zero _)))))
  | .cons head tail =>
    exact .impIntro (alternative (.logical (.premise .zero))
      (PRA.under _ (steps head)) (PRA.under _ (dispatch tail steps)))

def casesAt (ok : Proof Δ (provesAt scanner x y))
    (arith : ∀ e ∈ Stock.sourceStock, e.valid → Proof Δ (.imp
      (.conj (.eq x (.binary (Source.Quote.addr e.tree e.ctx) .zero .zero))
        (.eq y (Stock.ctxAt e .zero .zero))) R))
    (steps : BranchProofs scanner Δ x y R) : Proof Δ R :=
  arithmeticCases Stock.sourceValid (rest := restProgram) ok arith (dispatch restCases steps)

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
