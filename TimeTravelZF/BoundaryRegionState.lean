import TimeTravelZF.BoundaryRegionTrip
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

namespace Region
open Travel.Agreement.ProofTree.Depth

namespace Archive
open Travel.Inputs.Archive
variable {dst : Row n}


def schema (k : Nat) : Formula 2 := safe k (.var 0)
theorem free (k : Nat) : QuantifierFree (schema k) := .conj (.eq _ _) (.eq _ _)
theorem inst (k : Nat) (b : Term n) :
    (schema k).subst (Travel.Agreement.ProofTree.Path.binaryArgs b .zero) = safe k b := by
  simp only [schema,safe,Region.board,Region.valid,down,Marks.state,Marks.valid,companions,
    Entries.allAt,Inputs.passes,Inputs.bad,size,pair,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst]
  all_goals rfl

def test (k : Nat) := Inputs.Test.code (schema k)
def archive (k : Nat) (p : Term n) := Entries.allAt (test k) p .zero
def state (k : Nat) (p b : Term n) := Formula.conj (Identity.state k p b)
  (.conj (safe k b) (archive k p))

def page (ok : Proof Δ (archive k p)) (hit : Proof Δ (Travel.slot p i u)) :
    Proof Δ (safe k u) := by
  rw [← inst]
  exact (Inputs.Test.correct _ (free k)).take (Entries.get ok hit)

def givePage (ok : Proof Δ (safe k b)) : Proof Δ (Entries.valid (test k) .zero b) := by
  rw [← inst] at ok
  exact (Inputs.Test.correct _ (free k)).give ok

def change (log : Proof Δ (.eq q p)) (ok : Proof Δ (archive k p)) : Proof Δ (archive k q) :=
  (mapTwo (Inputs.check (Entries.step (test k))) (mapOne Lists.size log)
    (mapTwo .pairCode log (.refl _))).eqTrans ok

def store (ok : Proof Δ (state k p b)) : Proof Δ (archive k (savedPage p b)) :=
  change (extendEq _ _).symmEq (Entries.append (.conjRight (.conjRight ok))
    (givePage (.conjLeft (.conjRight ok))))

def rewriteState (log : Proof Δ (.eq q p)) (eq : Proof Δ (.eq u b))
    (ok : Proof Δ (state k p b)) : Proof Δ (state k q u) := by
  refine .conjIntro (Identity.rewriteState log eq (.conjLeft ok))
    (.conjIntro ?_ (change log (.conjRight (.conjRight ok))))
  rw [← inst]
  exact (Inputs.Test.correct _ (free k)).take
    ((mapTwo (test k) eq (.refl _)).eqTrans (givePage (.conjLeft (.conjRight ok))))

def initial (k : Nat) (N : Term n) : Proof Δ (state k .zero (opening k N)) :=
  .conjIntro (Identity.initial k N) (.conjIntro (initialSafe k N) (Entries.nil _ _))

def replaceControls (t : Term n) (ok : Proof Δ (state k p (Target.body d g m s))) :
    Proof Δ (state k p (Target.body d g m t)) := by
  let b := Target.body d g m s
  let u := Target.body d g m t
  have ds : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (fst u) (fst b)) :=
    (pairFields.left d _).eqTrans (pairFields.left d _).symmEq
  have graph : Proof Δ (.eq (parts u) (parts b)) :=
    (leftField (pairFields.right _ _)).eqTrans (leftField (pairFields.right _ _)).symmEq
  have marks : Proof Δ (.eq (companions u) (companions b)) :=
    (leftField (rightField (pairFields.right _ _))).eqTrans
      (leftField (rightField (pairFields.right _ _))).symmEq
  have len := (widthEq (Δ := Δ) k u).eqTrans
    ((mapTwo .add (.refl _) (mapOne Lists.size ds)).eqTrans (widthEq k b).symmEq)
  have prev := Proof.conjLeft (Proof.conjRight ok)
  exact .conjIntro (Identity.replaceControls t (.conjLeft ok))
    (.conjIntro (.conjIntro (Region.change (mapOne .rightCode graph) (onDots (.conjLeft prev) ds))
      (Marks.change marks (Marks.extend (.conjRight prev)
        (fun hx => replaceBound (PRA.under _ len.symmEq) (.refl _) hx)))) (.conjRight (.conjRight ok)))

def travel (guard : Return.Guards Δ k N p b x z s j a d u v w)
    (old : Proof Δ (state k p b)) : Proof Δ (state k p (output k u b (fields a d v j z))) := by
  have pages := Proof.conjRight (Proof.conjRight old)
  exact .conjIntro (Identity.travel guard (.conjLeft old))
    (.conjIntro (trip guard (.conjLeft old) (.conjLeft (.conjRight old)) (page pages guard.past)) pages)

end Archive

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
