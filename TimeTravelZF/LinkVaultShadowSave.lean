import TimeTravelZF.LinkVaultShadowStorage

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
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
namespace Storage
variable {zs shelf : Term n}
def valid (log vault shelf : Term n) :=
  Formula.conj (.eq (size log) (size vault)) (.conj (.eq (size log) (size shelf))
    (Entries.allAt inspect log (pair vault shelf)))

def empty : Proof Δ (valid .zero .zero .zero) :=
  .conjIntro (.refl _) (.conjIntro (.refl _) (Entries.nil _ _))

def assign (p : Proof Δ (Travel.slot vault k kids)) (q : Proof Δ (Travel.slot shelf k zs))
    (ok : Proof Δ (covers (frozen ident) ctx kids zs)) :
    Proof Δ (condition vault shelf k ident ctx) := by
  have left := (Inputs.value p).symmEq
  have right := (Inputs.value q).symmEq
  exact .conjIntro (p.eqTrans (mapOne .succ left)) (.conjIntro (q.eqTrans (mapOne .succ right))
    (Rows.rewrite (.refl _) left right ok))

def preserve (kids zs : Term n) (h : Proof Δ (Entries.valid inspect (pair vault shelf) x)) :
    Proof Δ (Entries.valid inspect (pair (snoc vault kids) (snoc shelf zs)) x) := by
  have e := History.unpack (Δ := Δ) x
  have prev := decode ((mapTwo inspect e (.refl (pair vault shelf))).eqTrans h)
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans (encode _ _ _ _ _
    (assign (Birth.keep kids (.conjLeft prev)) (Birth.keep zs (.conjLeft (.conjRight prev)))
      (.conjRight (.conjRight prev))))

def siteEq (j v pc l w : Term n) : Proof Δ (.eq (frozen (site j v pc l w)) w) :=
  Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (.refl (site j v pc l w)))))

def store (N s g f pc xs l a refs : Term n) (old : Proof Δ (valid log vault shelf))
    (ok : Proof Δ (covers w ctx kids zs)) :
    Proof Δ (valid (Links.add N s g f ctx pc w xs l a refs log)
      (snoc vault kids) (snoc shelf zs)) := by
  have len := Proof.conjLeft old
  have len' := Proof.conjLeft (Proof.conjRight old)
  have p := (mapTwo Lists.lookup (.refl (snoc vault kids)) len).eqTrans (Birth.last vault kids)
  have q := (mapTwo Lists.lookup (.refl (snoc shelf zs)) len').eqTrans (Birth.last shelf zs)
  have e : Proof Δ (.eq (frozen (Links.label N s g pc w l)) w) := siteEq _ _ _ _ _
  have here := reframe (mapOne .rightCode (mapOne bindings e)) ok
  exact .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Birth.length _ _).symmEq))
    (.conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ len').eqTrans (Birth.length _ _).symmEq))
      (Entries.append (Entries.move (.conjRight (.conjRight old)) (fun h => preserve kids zs h))
        (encode _ _ _ _ _ (assign p q here))))

def fetch (old : Proof Δ (valid log vault shelf)) (hit : Proof Δ (pointsTo log k f t r)) :
    Proof Δ (covers (Exit.branch (counter t) (Annotation.frame t)) (context r)
      (Env.get vault (Links.number r)) (Env.get shelf (Links.number r))) := by
  have info := decode (Entries.get (Proof.conjRight (Proof.conjRight old))
    (Proof.conjLeft (Proof.conjRight hit)))
  have e : Proof Δ (.eq (frozen (fixedPart t)) (Annotation.frame t)) := siteEq _ _ _ _ _
  exact reframe ((branchNumbers _ _).eqTrans (mapOne .rightCode (mapOne bindings e.symmEq)))
    (.conjRight (.conjRight info))
end Storage
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
