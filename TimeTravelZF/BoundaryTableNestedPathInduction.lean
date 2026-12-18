import TimeTravelZF.BoundaryTableNestedPathDispatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

namespace Retain

namespace PhysicalReturn
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested renaming test → physicalTest
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore (relation)
open ObjectWalk
open Depth.Ledger.Floyd (boardClosed)
variable {k : Nat} {key H out : Term n}

def prove (ih : Proof Δ (below (test k) H (context N p s log key r) (addr H d i)))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (query (test k) H (context N p s log key r) d i) := by
  let A := allowed H d i c
  let B := eitherAt s y v g f
  let C := Parametric.valid (physicalTest k) N p s log y g x c
  have F : Frame k (C :: B :: A :: Δ) H r d i N p s log key t v f x c h m y g :=
    ⟨PRA.under C (PRA.under B (PRA.under A ih)),PRA.under C (PRA.under B (PRA.under A e)),
      .logical (.premise (.succ (.succ .zero)))⟩
  exact submit e (.impIntro (.impIntro (.impIntro (dispatch F
    (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))))

def inductionStep (k : Nat) : Step (test k) := by
  intro n Γ H z d i ih
  have e := mapTwo .pairCode (Proof.refl (Δ := Γ) H) (Path.Copy.restore z)
  have previous := (mapTwo (Inputs.check (guarded (test k))) (.refl _) e.symmEq).eqTrans ih
  exact (mapTwo (test k) (.refl _) e).eqTrans (prove previous (Path.Copy.unpack _))

/-- The induction is on numerical path addresses in PRA. No external
well-formedness hypothesis on the proof code is needed. -/
def rebuildEither (dir : Proof Δ (eitherAt s y v g f))
    (old : Proof Δ (Parametric.valid (physicalTest k) N p s log y g x c)) :
    Proof Δ (Parametric.valid (physicalTest k) N p s log v f x (rebuild t v f x c h y g)) := by
  let r := pack t v f x c h .zero y g
  have law := extract (initial (Δ := Δ) (inductionStep k) c (context N p s log .zero r))
    (atRoot branch r)
  exact .impElim (.impElim (.impElim law (root c)) dir) old


def rebuildValid (dir : Proof Δ (matchAt s y v g f))
    (old : Proof Δ (Parametric.valid (physicalTest k) N p s log y g x c)) :
    Proof Δ (Parametric.valid (physicalTest k) N p s log v f x (rebuild t v f x c h y g)) :=
  rebuildEither (viaBoard dir) old

def reframe (eq : Proof Δ (Context.equalEnv v y))
    (old : Proof Δ (Parametric.valid (physicalTest k) N p s log y f x c)) :
    Proof Δ (Parametric.valid (physicalTest k) N p s log v f x (rebuild t v f x c h y f)) :=
  rebuildEither (viaEnv (.refl _) eq) old

end PhysicalReturn
end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
