#ifndef N_DESKTOP_H
#define N_DESKTOP_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef struct {
    const char *id;
    const char *label;
    bool primary;
    size_t destination;
    bool is_link;
} NDesktopAction;

typedef struct {
    const char *id;
    const char *heading;
    const char *const *texts;
    size_t text_count;
    const NDesktopAction *actions;
    size_t action_count;
} NDesktopScreen;

typedef struct {
    const char *title;
    const char *bundle_id;
    size_t initial;
    const NDesktopScreen *screens;
    size_t screen_count;
} NDesktopModel;

extern const NDesktopModel n_desktop;

/* Only controls advertised by the current screen are eligible for dispatch. */
static inline const NDesktopAction *n_desktop_control(const NDesktopModel *model,
                                                      size_t state, const char *id) {
    if (!model || !model->screens || state >= model->screen_count || !id || !*id)
        return NULL;
    const NDesktopScreen *screen = &model->screens[state];
    if (!screen->actions)
        return NULL;
    for (size_t i = 0; i < screen->action_count; ++i) {
        const NDesktopAction *candidate = &screen->actions[i];
        if (candidate->id && strcmp(candidate->id, id) == 0)
            return candidate;
    }
    return NULL;
}

static inline size_t n_desktop_transition(const NDesktopModel *model,
                                          size_t state, const char *id) {
    const NDesktopAction *control = n_desktop_control(model, state, id);
    return control && control->destination < model->screen_count ? control->destination : SIZE_MAX;
}

#endif
