import TimeTravelZF.TripAgreementProofTreeDepthLedgerTriggerPlan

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

namespace TriggerDraw
open Support (clock)
open Support.Check.Origin (stampAt insertionTape collectionTape leftHole rightHole colHole)

variable {ys : Fin 3 → Term n} {op : Nat} {prep : Program 3}

def route (h : Multi.Route Δ ys op) (lo : 18 ≤ op) (hi : op ≤ 19)
    (e : Proof Δ (.eq (.app Numeric.triggerStarts ys) (.app (TriggerPlan.start prep) ys))) :
    Proof Δ (.eq (.app Numeric.execute ys) (.app (TriggerPlan.start prep) ys)) := by
  refine h.draw (by omega) (by omega) ?_
  refine h.miss 17 (by omega) (h.miss 21 (by omega) (h.miss 23 (by omega) ?_))
  refine takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head) ?_
  refine takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head) ?_
  exact h.miss 20 (by omega) (h.miss 26 (by omega) e)

def prepare (prep : Program 3) (N p g s : Term n) (op : Nat) (d ctx pc w xs : Term n) :
    Proof Δ (.eq (.app (TriggerPlan.start prep) (Multi.pr N p g s (Multi.leaf op d ctx pc w xs)))
      (.ternary afterCode N (pair p (.unary .succ s)) (.app prep (args s g op d ctx w xs)))) := by
  let c := Multi.leaf op d ctx pc w xs
  let vs := Multi.pr N p g s c
  have hn : Proof Δ (.eq (.app (.proj 0) vs) N) := .equation (.proj 0 vs)
  have hp : Proof Δ (.eq (.app (.proj 1) vs) p) := .equation (.proj 1 vs)
  have hz : Proof Δ (.eq (.app (.proj 2) vs) (Anchor.packed g s c)) := .equation (.proj 2 vs)
  have board := firstField (secondField hz)
  have read := secondField (secondField hz)
  have cell := (firstEq (firstField read)).eqTrans (headEq _ _)
  have header := (firstEq cell).eqTrans (headEq _ _)
  have state := (unaryComp .pred _ vs board).eqTrans (predSucc _)
  have base := binaryComp retainedBase _ _ vs state (firstField hz)
  have dim := (unaryComp TriggerRecord.dimensions _ vs state).eqTrans (dimensions s)
  exact ternaryComp afterCode _ _ _ vs hn (binaryComp .pairCode _ _ vs hp board)
    (ternaryComp prep _ _ _ vs (binaryComp .pairCode _ _ vs base dim) (secondField header) (secondField read))

def planned (N p g s : Term n) (op : Nat) (d ctx pc w xs : Term n)
    (run : let vs := Multi.pr N (tableAt p) g s (Multi.leaf op d ctx pc w xs)
      Proof Δ (.eq (.app Numeric.execute vs) (.app (TriggerPlan.start prep) vs)))
    (plan : Proof Δ (.eq (.app prep (args s g op d ctx w xs)) z)) :
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (Multi.leaf op d ctx pc w xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s)) z)) :=
  (emitEq compiler Numeric.execute N p _).eqTrans (run.eqTrans
    ((prepare _ _ _ _ _ _ _ _ _ _ _).eqTrans (mapThree afterCode (.refl _) (.refl _) plan)))

def emitInsert (N p g s pc w : Term n)
    (sel : Proof Δ (Exit.selected ctx xs (neg (.unary TriggerKeys.insertKey (pair i (pair b c)))) y)) :
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (Multi.leaf 18 (pair i (pair b c)) ctx pc w xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s))
        (pair (insertMoves (Facts.pt w i) (Anchor.index s g) .zero)
          (pair y (insertArg (count s) (insertData s w c)))))) := by
  let d := pair i (pair b c)
  have h := Multi.route (Δ := Δ) N (tableAt p) g s .zero 18 d ctx .zero .zero pc w xs
  exact planned N p g s 18 d ctx pc w xs (prep := TriggerPlan.insertPlan)
    (route h (by decide) (by decide) (h.hit (.refl _))) (insertPlan (info _ _ _ _ _ _ _) sel)

def emitCollect (N p g s pc w : Term n)
    (sel : Proof Δ (Exit.selected ctx xs (neg (.unary TriggerKeys.collectKey (pair a c))) y)) :
    Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (Multi.leaf 19 (pair a c) ctx pc w xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s))
        (pair (collectMoves (Anchor.index s g) .zero)
          (pair y (collectArg (count s) (collectData s w a c)))))) := by
  have h := Multi.route (Δ := Δ) N (tableAt p) g s .zero 19 (pair a c) ctx .zero .zero pc w xs
  exact planned N p g s 19 (pair a c) ctx pc w xs (prep := TriggerPlan.collectPlan)
    (route h (by decide) (by decide) (h.miss 18 (by decide) (.refl _))) (collectPlan (info _ _ _ _ _ _ _) sel)

end TriggerDraw

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
