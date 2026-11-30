module AlgebraicGamesResilienceCoreExt

using AlgebraicGames
using AlgebraicGames: ProfunctorCoupling, OpenGameMorphism, GameCospan,
                      coarse_grain, coarsening_defect, cospan_states
import ResilienceCore as RC

function _game_coarsening_bound_impl(P::ProfunctorCoupling,
                                     blocks::AbstractVector{<:AbstractVector{<:Integer}};
                                     fine_model::Symbol=:fine_coupling,
                                     coarse_model::Symbol=:coarse_coupling,
                                     note::AbstractString="")
    defect = coarsening_defect(P, blocks)
    Pc = coarse_grain(P, blocks)
    msg = isempty(note) ?
          "Measure-weighted block-average coarsening from K=$(P.K) groups to $(Pc.K) blocks" :
          String(note)
    return RC.coarsening_bound(fine_model, coarse_model, defect;
                               metric=:l1, method=:lumping,
                               witness=(K_fine=P.K, K_coarse=Pc.K,
                                        blocks=[collect(Int, b) for b in blocks],
                                        coarse_coupling=Pc),
                               note=msg)
end

function RC.coarsening_bound(P::ProfunctorCoupling,
                             blocks::AbstractVector{<:AbstractVector{<:Integer}};
                             kwargs...)
    return _game_coarsening_bound_impl(P, blocks; kwargs...)
end

function _game_derivation_ledger_impl(m::OpenGameMorphism;
                                      model_name::Symbol=:open_game_morphism)
    ev = RC.DerivationEvent(:derive,
                            :open_game_morphism;
                            witness=(nstates=length(m.net.dynamics.states),
                                     ntransitions=length(m.net.dynamics.transitions),
                                     dom=(m.dom.forward, m.dom.backward),
                                     cod=(m.cod.forward, m.cod.backward)),
                            verification=:proved_lean,
                            note="OpenGameMorphism with $(length(m.net.dynamics.states)) states, " *
                                 "$(length(m.net.dynamics.transitions)) transitions, " *
                                 "dom=$(m.dom.forward)/$(m.dom.backward), " *
                                 "cod=$(m.cod.forward)/$(m.cod.backward)")
    return RC.ModelLedger(model_name, [ev])
end

function _game_derivation_ledger_impl(g::GameCospan;
                                      model_name::Symbol=:game_cospan)
    ev = RC.DerivationEvent(:derive,
                            :game_cospan;
                            witness=(nstates=length(cospan_states(g)),
                                     left=copy(g.left),
                                     right=copy(g.right)),
                            verification=:proved_lean,
                            note="GameCospan with $(length(cospan_states(g))) states, " *
                                 "left=$(g.left), right=$(g.right)")
    return RC.ModelLedger(model_name, [ev])
end

function _game_derivation_ledger_impl(P::ProfunctorCoupling;
                                      model_name::Symbol=:profunctor_coupling)
    ev = RC.DerivationEvent(:derive,
                            :profunctor_coupling;
                            witness=(K=P.K, total_mass=sum(P.m)),
                            verification=:proved_lean,
                            note="ProfunctorCoupling on K=$(P.K) groups (total mass $(sum(P.m)))")
    return RC.ModelLedger(model_name, [ev])
end

end # module AlgebraicGamesResilienceCoreExt
