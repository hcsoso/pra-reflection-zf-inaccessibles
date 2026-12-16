import TimeTravelZF.LinkVaultSpecialSupportCheckLog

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
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
namespace Check
def savedTag (w v k c : Term n) (m : Nat) :
    Proof Δ (.eq (which (Env.saved w v (pair (tagTerm m c) k))) (.numeral m)) :=
  (mapOne .leftCode (mapOne .pred (savedKind _ _ _ _))).eqTrans (headEq _ _)

def savedRep (w v kind k : Term n) :
    Proof Δ (.eq (rep (Env.saved w v (pair kind k))) v) :=
  (mapOne .leftCode (mapOne .pred (.conjLeft (Env.saveEq _ _ _)))).eqTrans (headEq _ _)

def savedChoice (w v k a c : Term n) :
    Proof Δ (.eq (chosen (Env.saved w v (pair (tagTerm 5 (pair a c)) k)))
      (Env.get (Env.obj w) a)) := by
  have obj := Proof.conjLeft (Env.saveEq (Δ := Δ) w v (pair (tagTerm 5 (pair a c)) k))
  have params := (mapOne .rightCode (mapOne .pred obj)).eqTrans (tailEq _ _)
  have kind := savedKind (Δ := Δ) w v (tagTerm 5 (pair a c)) k
  have body := (mapOne .rightCode (mapOne .pred kind)).eqTrans (tailEq _ _)
  exact mapTwo getDefault params ((mapOne .leftCode body).eqTrans (pairFields.left _ _))

def off {m q : Nat} {P : Formula n} (e : Proof Δ (.eq x (.numeral m))) (ne : m ≠ q) :
    Proof Δ (.imp (.eq x (.numeral q)) P) :=
  .impIntro (.absurd (.impElim (Anchor.distinct m q ne) ((PRA.under _ e.symmEq).eqTrans assumeEq)))

def left (ok : Proof Δ (demandAt N g u w .zero)) (tag : Proof Δ (.eq (which w) (.numeral 3))) :
    Proof Δ (condition N g u .zero w) :=
  .impIntro (PRA.under _ (.conjIntro (.impIntro (PRA.under _ ok))
    (.conjIntro (off tag (by decide)) (off tag (by decide)))))

def right (ok : Proof Δ (demandAt N g u w .zero)) (tag : Proof Δ (.eq (which w) (.numeral 4))) :
    Proof Δ (condition N g u .zero w) :=
  .impIntro (PRA.under _ (.conjIntro (off tag (by decide))
    (.conjIntro (.impIntro (PRA.under _ ok)) (off tag (by decide)))))

def collect (ok : Proof Δ (demandAt N g u w .one)) (tag : Proof Δ (.eq (which w) (.numeral 5))) :
    Proof Δ (condition N g u .zero w) :=
  .impIntro (PRA.under _ (.conjIntro (off tag (by decide))
    (.conjIntro (off tag (by decide)) (.impIntro (PRA.under _ ok)))))

def ordinary (N g u w : Term n) (nz : Proof Δ (nonzeroTerm l)) :
    Proof Δ (condition N g u l w) :=
  .impIntro (.absurd (.impElim (PRA.under _ nz) assumeEq))
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
