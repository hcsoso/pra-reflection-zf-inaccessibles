import TimeTravelZF.TripAgreementTripleReceiver

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track.Batch
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Exit Reindex Lowering Placement Funding Annotation
open Vault.Correspondence (agreement)
variable {ctx xs ann refs ms log : Term n}

variable {pc : Term n} {driver : Program 4}

def cutRows (N g pc xs l : Term n) (live : Proof Δ (Env.live (count s) (Env.obj w))) :
    Proof Δ (ObjectWalk.Mixed.ready (Exit.dst N s g) (token N s g pc w xs l)
      (Env.obj w) (Env.obj w) (Env.obj w)) :=
  .conjIntro (ObjectWalk.Mixed.onEncoded _ _ _ _ _ _ _ _
    (ObjectWalk.Mixed.save N (index s g) live)) (.refl _)

def cutBindings (N g : Term n) (live : Proof Δ (Env.live (count s) (Env.obj w))) :
    Proof Δ (Rows.done (Exit.dst N s g) (Env.obj w) (Env.obj w) (Env.obj w)) := by
  have H := cutRows N g .zero .zero .zero live
  refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
  exact Rows.encode (ObjectWalk.Mixed.reflexive (PRA.under _ H) assumeEq)

def cutCaller (ann refs log : Term n)
    (old : Funding.Ready Δ driver p i g s (cutCell f ctx l r) pc w xs)
    (nz : Proof Δ (nonzeroTerm l))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (obj : Proof Δ (ObjectWalk.Joint.valid f f (Exit.dst ((source driver).budget p) s g)
      (Env.obj w) (Env.obj w))) :
    let N := (source driver).budget p
    let m := markIndex N s g
    let next := Links.add N s g f ctx pc w xs l ann refs log
    Proof Δ (caller N p (Exit.dst N s g) next f (Travel.denial m (.unary .succ m) (Exit.branch pc w) xs)
      (token N s g pc w xs l) (Links.ref (size log) f ctx ann refs) w (Env.obj w) f w (Env.obj w)) := by
  let N := (source driver).budget p
  let q := Exit.start N s g
  let m := count q
  have e := Support.Check.header (Δ := Δ) m (.unary .succ m) m (Birth.fresh N q)
    (mark N q) (Exit.page N s g) (Birth.fresh N q) pc l w xs
  have ne : Proof Δ (nonzeroTerm (Annotation.left (token N s g pc w xs l))) :=
    .impIntro (.impElim (PRA.under _ nz) ((PRA.under _ (Proof.conjLeft e).symmEq).eqTrans assumeEq))
  have ticket := Mixed.oldTicket (Annotation.construct w xs (Denials.issue old)) ne
  have link := Proof.impElim (Links.decode (Links.issue (Δ := Δ) N s g f ctx pc w xs l ann refs log))
    (headEq _ _)
  have hit := Support.Check.Origin.retarget link (formulaEq (tailEq (.numeral 8) f).symmEq)
  have eq : Proof Δ (.eq (sourceF (Links.ref (size log) f ctx ann refs)) f) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  exact .conjIntro (Track.pack ⟨⟨ticket,hit⟩,eq,.conjRight e,cutRows _ _ _ _ _ live⟩)
    (.conjIntro (formulaEq (.refl _)) (.conjIntro (.refl _) obj))

def cut (old : Funding.Ready Δ driver p i g s (cutCell f ctx l r) pc w xs)
    (left : Proof Δ (provesAt Library.rule l (push f ctx)))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (obj : Proof Δ (ObjectWalk.Joint.valid f f (Exit.dst ((source driver).budget p) s g)
      (Env.obj w) (Env.obj w)))
    (rows : Proof Δ (allRows ((source driver).budget p) p s log w (Env.obj w) ctx xs ann refs ms)) :
    let N := (source driver).budget p
    let t := token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let next := Links.add N s g f ctx pc w xs l ann refs log
    Proof Δ (allRows N p (Exit.dst N s g) next w (Env.obj w) (push (neg f) ctx)
      (Exit.saved N s g (Exit.branch pc w) xs) (push t ann) (push ref refs)
      (push (packet t ref (Env.obj w)) ms)) :=
  proofAddress (appendAll _ (drawAll (index s g) .one rows))
    (cutCaller ann refs log old (Vault.Special.checked left) live obj)
end Track.Batch

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
