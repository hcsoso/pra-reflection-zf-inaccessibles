import TimeTravelZF.LinkVaultRow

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
def valid (N p s log vault : Term n) :=
  Formula.conj (.eq (size log) (size vault)) (Entries.allAt inspect log (base N p s log vault))

def empty (N p s : Term n) : Proof Δ (valid N p s .zero .zero) :=
  .conjIntro (.refl _) (Entries.nil _ _)

def changeList (eq : Proof Δ (.eq kids t)) (old : Proof Δ (covers s w ctx xs kids)) :
    Proof Δ (covers s w ctx xs t) :=
  .conjIntro (.conjLeft old) (.conjIntro ((mapOne Lists.size eq.symmEq).eqTrans
    (.conjLeft (.conjRight old))) ((mapTwo (Inputs.check (Inputs.inspect testRow)) (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode
        (.refl _) eq.symmEq)))).eqTrans (.conjRight (.conjRight old))))

def assign (hit : Proof Δ (Travel.slot vault k kids))
    (h : Proof Δ (covers (world N p (view s u)) (scope log) ctx xs kids)) :
    Proof Δ (condition N p s log vault k u ctx xs) := by
  have eq := (Inputs.value hit).symmEq
  exact .conjIntro (hit.eqTrans (mapOne .succ eq)) (changeList eq h)

def evolve (old : Proof Δ (valid N p s log vault))
    (link : ∀ {u : Term n}, Archive.Link (rise N) (rise (view s u)) (rise (view out u))) :
    Proof Δ (valid N p out log vault) := by
  refine .conjIntro (.conjLeft old) (Entries.move (.conjRight old) ?_)
  intro Γ x h
  have e := History.unpack (Δ := Γ) x
  have prev := decode ((mapTwo inspect e (.refl (base N p s log vault))).eqTrans h)
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans
    (encode _ _ _ _ (.conjIntro (.conjLeft prev) (Cert.relocate link (.conjRight prev))))

def draw (x k : Term n) (old : Proof Δ (valid N p s log vault)) :
    Proof Δ (valid N p (Birth.output N s x k) log vault) :=
  evolve old (fun {_} => drawLink _ _ _ _ _)

def trip (a d u v j z : Term n) (old : Proof Δ (valid N p s log vault)) :
    Proof Δ (valid N p (result s a d u v j z) log vault) :=
  evolve old (fun {_} => tripLink _ _ _ _ _ _ _ _ _)

def preserve (y kids : Term n) (h : Proof Δ (Entries.valid inspect (base N p s log vault) x)) :
    Proof Δ (Entries.valid inspect (base N p s (snoc log y) (snoc vault kids)) x) := by
  have e := History.unpack (Δ := Δ) x
  have prev := decode ((mapTwo inspect e (.refl (base N p s log vault))).eqTrans h)
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans (encode _ _ _ _
    (assign (Birth.keep kids (.conjLeft prev)) (growList y (.conjRight prev))))

def store (g orig ident a refs : Term n) (old : Proof Δ (valid N p s log vault))
    (live : Proof Δ (covers (world N p s) (scope log) ctx xs kids)) :
    Proof Δ (valid N p (Exit.dst N s g)
      (snoc log (History.item (size log) orig ident (Exit.page N s g) ctx xs a refs))
      (snoc vault kids)) := by
  let y := History.item (size log) orig ident (Exit.page N s g) ctx xs a refs
  have len := Proof.conjLeft old
  have slot := (mapTwo Lists.lookup (.refl (snoc vault kids)) len).eqTrans (Birth.last vault kids)
  have saved := Cert.relocate (captureLink N s g) live
  have prev := draw (index s g) (.numeral 2) old
  exact .conjIntro ((Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight prev) (fun h => preserve y kids h))
      (encode orig ident a refs (assign slot (growList y saved))))

def fetch (old : Proof Δ (valid N p s log vault)) (hit : Proof Δ (pointsTo log (size log) f t r)) :
    let dst := result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t)
      (origin t) (markDot t)
    Proof Δ (covers (world N p dst) (scope log) (context r) (Annotation.deps t)
      (Env.get vault (number r))) := by
  have info := decode (Entries.get (Proof.conjRight old) (Proof.conjLeft (Proof.conjRight hit)))
  exact Cert.relocate (resumeLink _ _ _ _ _ _ _ _) (.conjRight info)
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
