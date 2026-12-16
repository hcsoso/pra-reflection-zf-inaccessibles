import TimeTravelZF.LinkVaultJoin

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
variable {driver : Program 4} {R : Formula n}

/-- A continuation may use the entire successor invariant under the
local assumption supplied by scanner case analysis. -/
def Next (Δ : List (Formula n)) (driver : Program 4) (p i : Term n) (R : Formula n) :=
  ∀ {F : Formula n} {g s x ctx pc w xs a book log refs kids vault : Term n},
    State (F :: Δ) driver p (.unary .succ i) g s x ctx pc w xs a book log refs kids vault →
    Proof (F :: Δ) R

def nextLegal (driver : Program 4) (p i : Term n) :
    Next Δ driver p i ((source driver).data.legalAt p (.unary .succ i)) :=
  fun v => v.live.state.run.state.checked.state.site.sync.legal


variable (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
  (step : Next Δ driver p i R)
include old step

def applyCut : Proof Δ (.imp (enabled cutRule Replace.scanner x ctx) R) := by
  let F := enabled cutRule Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have eq := Proof.conjLeft (cutElim (rule := Replace.scanner) (x := x) (g := ctx)
    (.conjLeft en) (.conjRight en))
  exact .impIntro (step (((old.extend F).rewrite eq).right (rewriteEnabled eq en)))

def applyClash : Proof Δ (.imp (enabled clashRule Replace.scanner x ctx) R) := by
  let F := enabled clashRule Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have eq := Proof.conjLeft (clashElim en)
  exact .impIntro (step (((old.extend F).rewrite eq).clash (rewriteEnabled eq en)))

def applyKeep (d : Nat) : Proof Δ (.imp (enabled (Keep.rule d) Replace.scanner x ctx) R) := by
  let F := enabled (Keep.rule d) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have parts := Keep.elim en
  have state := (old.extend F).rewrite (Proof.conjLeft parts)
  have inc := subsetBridge d (Proof.conjLeft (Proof.conjRight parts))
  exact .impIntro (step (state.restrict inc (Library.promote (.conjRight (.conjRight parts)))))

def applySingle : Proof Δ (.imp (enabled Single.rule Replace.scanner x ctx) R) := by
  let F := enabled Single.rule Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have details := Single.elim en
  have state := (old.extend F).rewrite (Proof.conjLeft details)
  have sub := subCons (memberBridge (Proof.conjLeft (Proof.conjRight details))) (subNil ctx)
  exact .impIntro (step (state.restrict sub (Library.promote (.conjRight (.conjRight details)))))

def applyFreshKeep : Proof Δ (.imp (enabled Fresh.keepRule Replace.scanner x ctx) R) := by
  let F := enabled Fresh.keepRule Replace.scanner x ctx
  let h := argument x
  have en := branchAssumption (Δ := Δ) F
  have details := Fresh.keepElim en
  have eq := Proof.conjLeft (Proof.conjRight details)
  have cellEq : Proof (F :: Δ) (.eq x (unaryCell 1 h ctx (lhs x))) :=
    (Proof.conjLeft details).eqTrans (mapTwo .nodeCode
      (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (.refl (tagTerm 1 h)) eq.symmEq))
      (.refl (pair (lhs x) .zero)))
  have diag : Proof (F :: Δ) (Travel.sub h h) :=
    .conjLeft (diagonalLaw.prove diagonalRules h .zero .zero)
  have inclusion := (mapTwo Lists.included (.refl h) eq).eqTrans
    (Travel.weaken Fresh.bank (Travel.weaken Fresh.banks diag))
  have state := (old.extend F).rewrite cellEq
  exact .impIntro (step (state.restrict inclusion (Library.promote (.conjRight (.conjRight details)))))

def applyInserted : Proof Δ (.imp (enabled insertedRule Replace.scanner x ctx) R) := by
  let F := enabled insertedRule Replace.scanner x ctx
  have details := insertedElim (branchAssumption (Δ := Δ) F)
  have state := (old.extend F).rewrite (Proof.conjLeft (Proof.conjRight details))
  let t := tl (tl ctx)
  have diag : Proof (F :: Δ) (Travel.sub t t) :=
    .conjLeft (diagonalLaw.prove diagonalRules t .zero .zero)
  have inclusion : Proof (F :: Δ) (Travel.sub (withoutSecond ctx) ctx) :=
    (mapTwo Lists.included (.refl _) (Proof.conjLeft details)).eqTrans
      (subCons (memHead _ _) (Travel.weaken (hd ctx) (Travel.weaken (hd (tl ctx)) diag)))
  exact .impIntro (step (state.restrict inclusion (Library.promote (.conjRight (.conjRight details)))))

def applyUnpack : Proof Δ (.imp (enabled unpackRule Replace.scanner x ctx) R) :=
  .impIntro (step ((old.extend _).unpack (branchAssumption _)))

def applySplit : Proof Δ (.imp (enabled splitRule Replace.scanner x ctx) R) := by
  let F := enabled splitRule Replace.scanner x ctx
  have info := terminalElim (branchAssumption (Δ := Δ) F)
  have state := (old.extend F).rewrite (Proof.conjLeft info)
  have head := Proof.conjRight info
  have rest := Proof.conjRight head
  exact .impIntro (step (state.split (memberBridge (.conjLeft head))
    (memberBridge (.conjLeft rest)) (memberBridge (.conjRight rest))))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
