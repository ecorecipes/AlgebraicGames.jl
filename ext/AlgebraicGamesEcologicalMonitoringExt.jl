module AlgebraicGamesEcologicalMonitoringExt

using AlgebraicGames
using AlgebraicGames: Lens, MFGProblem, pure_lens, observed_mfg
import EcologicalMonitoring as EM

"""
    observation_lens(ch::EcologicalMonitoring.ObservationChannel) -> Lens

Lift an `ObservationChannel` `L[y, θ] = P(y | θ)` into a linear `Lens`:
- Forward: `p ↦ L * p` (`marginal_observations`)
- Backward: `r ↦ L' * r` (adjoint value pullback along the observation channel)

Satisfies exact functoriality:
`observation_lens(compose_channels(c1, c2)) == observation_lens(c1) ⋅ observation_lens(c2)`
and `observation_lens(identity_channel(states)) == identity_lens()`.
"""
function _observation_lens_impl(ch::EM.ObservationChannel)
    L = copy(ch.likelihood)
    Lt = copy(transpose(L))
    return pure_lens(p -> L * collect(p), r -> Lt * collect(r))
end

function _surveillance_observed_mfg_impl(prob::MFGProblem, ch::EM.ObservationChannel;
                                         state_projection::Function=identity,
                                         obs_to_state::Function=identity)
    obs_lens = _observation_lens_impl(ch)
    wrapped_lens = Lens(m -> begin
                            p = state_projection(m)
                            y, back = obs_lens.run(p)
                            (obs_to_state(y), back)
                        end)
    return observed_mfg(prob, wrapped_lens)
end

end # module AlgebraicGamesEcologicalMonitoringExt
