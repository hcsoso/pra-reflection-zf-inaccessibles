import TimeTravelZF.TripAgreementProofTreeDepthColorBirth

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
namespace Color
open Ledger (related)

namespace Boards

def board (s : Term n) := Formula.conj (coherent s) (Picture.all s)
def schema : Formula 2 := board (view (.var 1) (.var 0))
theorem free : QuantifierFree schema := .conj (.eq _ _) (.eq _ _)
theorem inst (s u : Term n) : schema.subst (Path.binaryArgs u s) = board (view s u) := by
  simp only [schema,board,view,coherent,Color.valid,Picture.all,Entries.allAt,Inputs.passes,
    Inputs.bad,size,pair,Travel.graph,dots,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst]
  all_goals rfl

def test := Test.code schema
def archive (s : Term n) := Entries.allAt test (fst s) s
def valid (s : Term n) := Formula.conj (board s) (archive s)
def get (h : Proof Δ (archive s)) (hit : Proof Δ (Travel.slot (fst s) i u)) :
    Proof Δ (board (view s u)) := by
  rw [← inst]
  exact (Test.correct _ free).take (Entries.get h hit)

def give (h : Proof Δ (board (view s u))) : Proof Δ (Entries.valid test s u) := by
  rw [← inst] at h
  exact (Test.correct _ free).give h

def collect (h : ∀ {P : Formula n} {u : Term n}, Proof (P :: Δ) (mem (fst s) u) →
    Proof (P :: Δ) (board (view s u))) : Proof Δ (archive s) :=
  Entries.build (.impIntro (give (h (slotMem (Inputs.available assumeEq)))))

def rebase (ds : Proof Δ (.eq (dots t) (dots s))) (gs : Proof Δ (.eq (graph t) (graph s)))
    (keep : ∀ {P : Formula n} {i a : Term n}, Proof (P :: Δ) (Travel.slot (fst s) i a) →
      Proof (P :: Δ) (Travel.slot (fst t) i a)) (h : Proof Δ (board s)) :
    Proof Δ (board t) := by
  refine .conjIntro (Color.transfer ds gs (.conjLeft h)) (Picture.collect ?_)
  intro P i lt
  have src := (mapTwo Lists.lookup (PRA.under P ds.symmEq) (.refl i)).eqTrans (Inputs.available lt)
  have old := Picture.get (PRA.under P (Proof.conjRight h)) src
  refine Picture.transport old (keep (Inputs.available (.conjLeft old))) ?_
  intro Q j pos
  have e := PRA.under Q (PRA.under P ds.symmEq)
  exact .conjIntro (replaceBound (mapOne Lists.size e) (.refl _) pos) (Picture.identical _ e)

def same (ds : Proof Δ (.eq (dots t) (dots s))) (gs : Proof Δ (.eq (graph t) (graph s)))
    (ar : Proof Δ (.eq (fst t) (fst s))) (h : Proof Δ (board s)) : Proof Δ (board t) :=
  rebase ds gs (fun h => (mapTwo Lists.lookup (PRA.under _ ar) (.refl _)).eqTrans h) h

def pages (ar : Proof Δ (.eq (fst t) (fst s))) (h : Proof Δ (archive s)) : Proof Δ (archive t) := by
  refine collect ?_
  intro P u hit
  have old := get (PRA.under P h) (Reindex.search (changeMem (PRA.under P ar.symmEq) hit))
  have eq := mapTwo .pairCode (PRA.under P ar) (.refl u)
  exact same (mapOne .leftCode (mapOne .rightCode eq))
    (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eq))))
    (mapOne .leftCode eq) old

end Boards
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
